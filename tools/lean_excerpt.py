#!/usr/bin/env python3
"""Generate lean_excerpt.tex: verbatim excerpts of the ObddLB sources.

The appendix of main.tex shows the top-level Lean statements and the definitions they
rest on. To keep that text faithful, it is cut out of the Lean sources by this script,
never typed by hand. Each block starts at a line matching a pattern (its docstring) and
runs to the next blank line ("para"), to the end of the statement, the line ending in
":=" ("stmt", proof omitted), or to the end of a definition's signature, the line ending in
":=" or "where" ("sig", body omitted). Non-ASCII characters are rendered through listings'
mathescape, so the .tex file is pure ASCII and compiles with pdflatex.

Usage (from anywhere):
    python3 lean_excerpt.py           # write lean_excerpt.tex
    python3 lean_excerpt.py --check   # fail if it is stale, or a stated line count or a
                                      # cited theorem number is wrong

--check also counts the lines of the Lean library (ObddLB.lean and every .lean file under
ObddLB/, as `wc -l` does; Audit.lean is not part of the library) and fails unless main.tex,
next to lean_excerpt.tex, states the total, the number of files and the lines of
Random/Vendor.lean in the sentence count_phrases() gives, and likewise for the ancillary
README (ANC_README.md next to this script, or README.md in the package), if present.

--check also checks the paper's statement numbers cited outside the paper. It numbers the
sections and theorem-like environments of main.tex as LaTeX does and, if the compiled
main.aux is next to main.tex (or given with --aux FILE), requires the two to agree, so a
stale main.aux fails. Then every document that cites the paper (the READMEs, the axiom
audit) must contain each phrase that cite_phrases() gives for it, with the numbers of the
labels filled in, and every numbered citation in it ("Theorem 1.3", "§9", "Appendix A") must
lie inside one of those phrases. A renumbering therefore fails the check until the
documents are updated, and a new citation fails it until it is registered here.

The script finds the ObddLB Lean project and the lean_excerpt.tex that main.tex inputs from
its own location, in each of the three layouts it ships in:
  - the arXiv package: the script sits in anc/ next to anc/ObddLB, and lean_excerpt.tex
    is at the top level, next to main.tex;
  - the artifact repository: the script sits in tools/, next to ObddLB/ and paper/, and
    lean_excerpt.tex is in paper/;
  - the research repository: the script sits in the paper's submission/ directory, the
    excerpt is in the paper's directory, and ObddLB is in the formalization directory at
    the repository root.
Override either with --src DIR (the ObddLB project directory) and --out FILE.

--audit prints the axiom audit Audit.lean: `#print axioms` for every Lean name cited in the
paper's formal-verification section (a name cited without its namespace stands for every
declaration of that name in the sources; a cited identifier that names no declaration is an
error), then the names in AUDIT_EXTRA_NAMES. If the Lean project holds an Audit.lean (package and
artifact layouts), --check also fails unless it is exactly this text.

--fill FILE prints FILE with its placeholders filled in (@AUDIT_COUNT@, @MODULE_COUNT@,
@PDF_SHA256@, @PDF_EPOCH@, @PDF_DATE@, and the @CHALLENGE_...@ counts; see fill()), so that the
READMEs need no hand edit when the pin or the paper moves.

The challenge package ObddChallenge (one file of statements, compared with the library by
Comparator) is looked for beside the ObddLB project directory, or at --challenge DIR. Its files
are never counted with the library's. If it is there, --check also runs check_challenge(). --pdf-epoch prints the SOURCE_DATE_EPOCH that reproduces the committed
main.pdf (its creation date).
"""
import hashlib
import json
import re
import sys
import textwrap
import zlib
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent


def option(name):
    if name in sys.argv:
        i = sys.argv.index(name)
        if i + 1 >= len(sys.argv):
            sys.exit(f"{name} needs an argument")
        return Path(sys.argv[i + 1]).resolve()
    return None


if (HERE / "ObddLB" / "lakefile.toml").is_file():  # package layout: anc/lean_excerpt.py
    LAYOUT, PROJECT, OUT = "package", HERE / "ObddLB", HERE.parent / "lean_excerpt.tex"
elif (HERE.parent / "ObddLB" / "lakefile.toml").is_file() and (HERE.parent / "paper").is_dir():
    # artifact-repository layout: tools/lean_excerpt.py, ObddLB/, paper/
    LAYOUT, PROJECT, OUT = "artifact", HERE.parent / "ObddLB", HERE.parent / "paper" / "lean_excerpt.tex"
else:  # repository layout: paper_obdd/submission/lean_excerpt.py
    LAYOUT, PROJECT, OUT = ("research", HERE.parent.parent / "261004_formal" / "ObddLB",
                            HERE.parent / "lean_excerpt.tex")
PROJECT = option("--src") or PROJECT
OUT = option("--out") or OUT
AUX = option("--aux") or OUT.parent / "main.aux"
SRC = PROJECT / "ObddLB"
CHALLENGE = option("--challenge") or PROJECT.parent / "ObddChallenge"

# (heading, file, regex for the first line, mode)
BLOCKS = [
    ("Clauses and satisfaction (Basic.lean; \\texttt{namespace ObddLB}, "
     "\\texttt{variable \\{$\\alpha$ : Type*\\} [DecidableEq $\\alpha$]})", None, None, None),
    (None, "Basic.lean", r"^/-- A literal", "para"),
    (None, "Basic.lean", r"^/-- A clause: a finite set", "para"),
    (None, "Basic.lean", r"^/-- The assignment `σ` satisfies the clause", "para"),
    (None, "Basic.lean", r"^/-- The assignment `σ` satisfies every clause", "para"),
    ("The random model (Random/Vendor.lean, from openai/math; "
     "\\texttt{namespace ObddLB.Vendor})", None, None, None),
    (None, "Random/Vendor.lean", r"^/-- A `k`-clause over `Fin n`", "para"),
    (None, "Random/Vendor.lean", r"^instance clauseFintype ", "para"),
    (None, "Random/Vendor.lean", r"^/-- The uniform average", "para"),
    ("From a random formula to a clause family (Random/Formula.lean; "
     "\\texttt{variable \\{n k m : $\\mathbb{N}$\\}})", None, None, None),
    (None, "Random/Formula.lean", r"^/-- The clause of a model clause", "para"),
    (None, "Random/Formula.lean", r"^/-- The clause family of an indexed formula", "para"),
    ("Refutations, recorded by their labels (TheoremD.lean, Reorder.lean)", None, None, None),
    (None, "TheoremD.lean", r"^/-- An OBDD\(∧\) refutation of `F`", "para"),
    (None, "Reorder.lean", r"^/-- An OBDD\(∧, r\) derivation from `F`", "para"),
    (None, "Reorder.lean", r"^/-- An OBDD\(∧, r\) refutation:", "para"),
    ("OBDDs and what they compute (Random/ObddSize.lean; all but the first inside "
     "\\texttt{namespace OBDD}, \\texttt{variable [Fintype $\\alpha$] \\{pos : $\\alpha\\to\\mathbb{N}$\\} "
     "(B : OBDD $\\alpha$ pos)})", None, None, None),
    (None, "Random/ObddSize.lean", r"^/-- An ordered binary decision diagram", "para"),
    (None, "Random/ObddSize.lean", r"^/-- `val` solves the node equations", "para"),
    (None, "Random/ObddSize.lean", r"^/-- `B` computes `f`", "para"),
    (None, "Random/ObddSize.lean", r"^/-- The node equations have a solution", "stmt"),
    (None, "Random/ObddSize.lean", r"^/-- The node equations have at most one solution", "stmt"),
    ("Evaluation (Random/ObddSize.lean, same namespace and variables; \\texttt{Kmax} from "
     "Greedy.lean, \\texttt{namespace ObddLB})", None, None, None),
    (None, "Greedy.lean", r"^/-- One past the largest position", "para"),
    (None, "Random/ObddSize.lean", r"^/-- The child selected by `z` at node `i`", "para"),
    (None, "Random/ObddSize.lean", r"^/-- The induction measure", "para"),
    (None, "Random/ObddSize.lean", r"^/-- Evaluation of a node by following steps", "para"),
    ("Refutations whose lines are OBDDs (Random/Semantic.lean; \\texttt{namespace ObddLB}, "
     "\\texttt{variable \\{$\\alpha$ : Type*\\} [DecidableEq $\\alpha$] [Fintype $\\alpha$]}; the "
     "first two inside \\texttt{namespace OBDD}, \\texttt{variable \\{pos : $\\alpha\\to\\mathbb{N}$\\}})",
     None, None, None),
    (None, "Random/Semantic.lean", r"^/-- The function computed by `B`", "para"),
    (None, "Random/Semantic.lean", r"^/-- `B` computes `f` iff", "stmt"),
    (None, "Random/Semantic.lean", r"^/-- An OBDD\(∧\) refutation of `F` in order", "para"),
    (None, "Random/Semantic.lean", r"^/-- An OBDD\(∧, r\) refutation of `F`", "para"),
    ("From OBDD lines to labels and back (Random/Semantic.lean; \\texttt{namespace "
     "ObddRefutation}, \\texttt{variable \\{F : Finset (Clause $\\alpha$)\\} \\{pos : "
     "$\\alpha\\to\\mathbb{N}$\\}}; the $\\mathrm{OBDD}(\\wedge,\\mathrm r)$ versions in "
     "\\texttt{namespace ObddRRefutation} are analogous)", None, None, None),
    (None, "Random/Semantic.lean", r"^noncomputable def label \(P : ObddRefutation F pos\)", "para"),
    (None, "Random/Semantic.lean", r"^theorem label_spec \(P : ObddRefutation F pos\)", "stmt"),
    (None, "Random/Semantic.lean", r"^/-- \*\*The induced label refutation\*\*: same length, labels", "para"),
    (None, "Random/Semantic.lean", r"^theorem computes_label \(P : ObddRefutation F pos\)", "stmt"),
    (None, "Random/Semantic.lean", r"^/-- \*\*Converse\.\*\* A label refutation together with OBDDs", "sig"),
    ("Non-vacuity (Random/Semantic.lean; \\texttt{namespace SemanticExample})", None, None, None),
    (None, "Random/Semantic.lean", r"^/-- `ObddRefutation` is inhabited", "stmt"),
    ("The size events and the top-level theorems (Random/Final.lean; \\texttt{open Filter "
     "Finset}; proofs omitted)",
     None, None, None),
    (None, "Random/Final.lean", r"^/-- Every OBDD\(∧\) refutation, in every order", "para"),
    (None, "Random/Final.lean", r"^/-- Every OBDD\(∧, r\) refutation has a line", "para"),
    (None, "Random/Final.lean", r"^/-- \*\*Main theorem \(sizes\)", "stmt"),
    (None, "Random/Final.lean", r"^/-- \*\*Main theorem for OBDD", "stmt"),
    ("The headline theorems: every refutation whose lines are OBDDs (Random/Semantic.lean; "
     "\\texttt{open Filter Finset}; proofs omitted)", None, None, None),
    (None, "Random/Semantic.lean", r"^/-- Every OBDD\(∧\) refutation of the formula", "para"),
    (None, "Random/Semantic.lean", r"^/-- Every OBDD\(∧, r\) refutation of the formula", "para"),
    (None, "Random/Semantic.lean", r"^/-- \*\*Main theorem, semantic form", "stmt"),
    (None, "Random/Semantic.lean", r"^/-- \*\*Main theorem for OBDD\(∧, r\), semantic form", "stmt"),
    ("Every signing (Random/Signs.lean; \\texttt{variable \\{n m k : $\\mathbb{N}$\\}}; proofs "
     "omitted)", None, None, None),
    (None, "Random/Signs.lean", r"^/-- `w'` and `w` have the same supports", "para"),
    (None, "Random/Signs.lean", r"^/-- `E` holds for every signing of the supports", "para"),
    (None, "Random/Signs.lean", r"^/-- \*\*Theorems `thm:main` and `thm:ext` \(i\), for every signing", "stmt"),
    ("The deterministic criterion (Criterion.lean; proof omitted)", None, None, None),
    (None, "Criterion.lean", r"^/-- \*\*Theorem `thm:structp`, OBDD\(∧\)\.", "stmt"),
    (None, "Criterion.lean", r"^/-- \*\*Theorem `thm:structp`, OBDD\(∧, r\)", "stmt"),
    ("Derivations whose lines are OBDDs, with designated labels (Random/Derivation.lean; "
     "\\texttt{namespace ObddRDerivation} for the second)", None, None, None),
    (None, "Random/Derivation.lean", r"^/-- An OBDD\(∧, r\) derivation from `F` whose lines are OBDDs", "para"),
    (None, "Random/Derivation.lean", r"^/-- The derivation builds `⋀F`", "para"),
    ("The compilation lower bound (Random/Intermediate.lean, Random/Signs.lean; proofs omitted)",
     None, None, None),
    (None, "Random/Intermediate.lean", r"^/-- Every OBDD\(∧, r\) derivation whose final label contains a subfamily of density", "para"),
    (None, "Random/Intermediate.lean", r"^/-- \*\*Corollary `cor:compile`, first part, on the random formula, for every signing", "stmt"),
    (None, "Random/Intermediate.lean", r"^/-- The same conclusion for every derivation that builds", "para"),
    (None, "Random/Intermediate.lean", r"^/-- \*\*Theorem `thm:threshold` \(i\) for `α > 1/\(k−1\)`, for every signing, with no hypothesis and", "stmt"),
    (None, "Random/Signs.lean", r"^/-- Some set of clause positions has more than `d` times", "para"),
    (None, "Random/Intermediate.lean", r"^/-- \*\*Theorem `thm:threshold` \(i\), for every signing, modulo the dense part, with the", "stmt"),
    ("Implied clauses (Redundancy.lean; proofs omitted)", None, None, None),
    (None, "Redundancy.lean", r"^/-- \*\*Lemma R\.\*\*", "stmt"),
    (None, "Redundancy.lean", r"^/-- \*\*Corollary R\.\*\*", "stmt"),
    ("The compilation lower bound without labels (Random/LabelFree.lean; proofs omitted)",
     None, None, None),
    (None, "Random/LabelFree.lean", r"^/-- In every OBDD\(∧, r\) derivation from `F`, every line `e` that computes", "para"),
    (None, "Random/LabelFree.lean", r"^/-- \*\*Theorem `thm:threshold` \(i\) without labels for `α > 1/\(k−1\)`, for every signing", "stmt"),
    (None, "Random/LabelFree.lean", r"^/-- \*\*Theorem `thm:threshold` \(i\) without labels, for every signing, modulo the dense part", "stmt"),
    (None, "Random/LabelFree.lean", r"^/-- \*\*The core\.\*\* With probability tending to `1`, for every signing: if some set of clause", "stmt"),
    (None, "Random/LabelFree.lean", r"^/-- `random_kcnf_labelfree_dense_allsigns` for the formula as drawn", "stmt"),
    (None, "Random/LabelFree.lean", r"^/-- `random_kcnf_labelfree_above_allsigns` for the formula as drawn", "stmt"),
    ("Essential clauses (Random/Essential.lean; proofs omitted)", None, None, None),
    (None, "Random/Essential.lean", r"^/-- \*\*Every clause is essential \(deterministic\)\.\*\*", "stmt"),
    (None, "Random/Essential.lean", r"^/-- For every clause position `i`, some assignment falsifies", "para"),
    (None, "Random/Essential.lean", r"^/-- \*\*Every clause is essential, for every signing, modulo FPS", "stmt"),
    (None, "Random/Essential.lean", r"^/-- `random_kcnf_essential_fps_allsigns` for the formula as drawn", "stmt"),
    ("Polynomial compilation below the threshold (PolyCompile.lean, Random/SPS.lean; proof "
     "omitted)", None, None, None),
    (None, "Random/SPS.lean", r"^/-- `H_k\(n,m\)`: the `m`-element sets", "para"),
    (None, "PolyCompile.lean", r"^/-- The primal graph of a hypergraph", "para"),
    (None, "PolyCompile.lean", r"^/-- Every connected component of the hypergraph `E` has at most", "para"),
    (None, "Random/SPS.lean", r"^/-- Some order and some OBDD\(∧\) derivation in that order build", "para"),
    (None, "Random/SPS.lean", r"^/-- \*\*Theorem `thm:threshold` \(ii\), for every signing, modulo the component", "stmt"),
    ("The final OBDD (Random/FPS.lean, Random/FinalObdd.lean, Random/Signs.lean; proof omitted)",
     None, None, None),
    (None, "Random/FPS.lean", r"^/-- The property of FPS Theorem 2\.2 for a multi-hypergraph", "para"),
    (None, "Random/FinalObdd.lean", r"^/-- Satisfiable, and in every order a cut of width", "para"),
    (None, "Random/Signs.lean", r"^/-- \*\*Theorem `thm:final`, OBDD part, for every signing", "stmt"),
    ("Further definitions used in the statements above (Basic.lean, Greedy.lean, Width.lean; "
     "\\texttt{graphOf S} is the clause-intersection graph on \\texttt{S})", None, None, None),
    (None, "Basic.lean", r"^/-- The variables of a clause\.", "para"),
    (None, "Basic.lean", r"^/-- A clause is proper", "para"),
    (None, "Basic.lean", r"^/-- The variables of a family of clauses", "para"),
    (None, "Basic.lean", r"^/-- The clause-intersection graph on all clauses", "para"),
    (None, "Basic.lean", r"^/-- The clause graph of a family `S`", "para"),
    (None, "Greedy.lean", r"^/-- `C` and `C'` are joined by a walk of length", "para"),
    (None, "Greedy.lean", r"^/-- The radius-`r` ball around `C`", "para"),
    (None, "Width.lean", r"^/-- Combine a prefix assignment", "para"),
    (None, "Width.lean", r"^/-- The distinct subfunctions of `f` after fixing", "para"),
    (None, "Width.lean", r"^/-- Width of `f` at the cut `L`", "para"),
]

# Non-ASCII characters and their rendering inside $...$ (listings mathescape).
MATH = {
    "∀": r"\forall", "∃": r"\exists", "→": r"\to", "↔": r"\leftrightarrow",
    "∧": r"\wedge", "∨": r"\vee", "¬": r"\neg", "≤": r"\le", "≥": r"\ge", "≠": r"\ne",
    "∈": r"\in", "∉": r"\notin", "∪": r"\cup", "∩": r"\cap", "⊆": r"\subseteq",
    "×": r"\times", "⊕": r"\oplus", "∑": r"\textstyle\sum", "·": r"\cdot",
    "ℕ": r"\mathbb{N}", "ℝ": r"\mathbb{R}", "⌊": r"\lfloor", "⌋": r"\rfloor",
    "₊": r"_{+}", "₁": r"_{1}", "₂": r"_{2}", "₀": r"_{0}",
    "α": r"\alpha", "β": r"\beta", "σ": r"\sigma", "ρ": r"\rho", "ν": r"\nu",
    "θ": r"\theta", "π": r"\pi", "μ": r"\mu", "λ": r"\lambda", "δ": r"\delta",
    "−": r"-", "∖": r"\setminus", "§": r"\S", "⋀": r"\bigwedge", "⟨": r"\langle", "⟩": r"\rangle",
    "↥": r"\uparrow", "ε": r"\varepsilon", "κ": r"\kappa", "γ": r"\gamma", "ι": r"\iota", "Ω": r"\Omega", "η": r"\eta", "↦": r"\mapsto", "≃": r"\simeq", "τ": r"\tau", "φ": r"\varphi", "ψ": r"\psi", "⌈": r"\lceil", "⌉": r"\rceil",
}


def extract(fname, pattern, mode):
    lines = (SRC / fname).read_text(encoding="utf-8").splitlines()
    starts = [i for i, l in enumerate(lines) if re.search(pattern, l)]
    if len(starts) != 1:
        sys.exit(f"{fname}: pattern {pattern!r} matched {len(starts)} lines (need 1)")
    out = []
    for line in lines[starts[0]:]:
        if mode == "para" and not line.strip():
            break
        if mode == "stmt" and " :=" in line and not line.rstrip().endswith(":="):
            out.append(line[:line.index(" :=") + 3])  # one-line statement: drop the proof
            break
        out.append(line)
        if mode == "stmt" and line.rstrip().endswith(":="):
            break
        if mode == "sig" and line.rstrip().endswith((":=", " where")):
            break
    else:
        if mode in ("stmt", "sig"):
            sys.exit(f"{fname}: statement at {pattern!r} has no ':='")
    return out


def lean_counts():
    """(total lines, files, lines of Random/Vendor.lean) of the ObddLB library."""
    files = [PROJECT / "ObddLB.lean"] + sorted(SRC.rglob("*.lean"))
    lines = {f: f.read_bytes().count(b"\n") for f in files}
    return sum(lines.values()), len(files), lines[SRC / "Random" / "Vendor.lean"]


def count_phrases(total, files, vendor):
    """The sentences, up to whitespace, that state the counts in each document."""
    own = total - vendor
    return {
        "main.tex": [f"{total:,}".replace(",", "{,}") + f" lines in {files} files, of which the "
                     f"{vendor} lines of \\texttt{{Random/Vendor.lean}} are adapted from openai/math"],
        "README": [f"Size: {total:,} lines of Lean in {files} files. Of these, {vendor} lines "
                   f"(`ObddLB/Random/Vendor.lean`) are adapted from openai/math",
                   f"the other {own:,} lines are our own."],
    }


def check_counts():
    total, files, vendor = lean_counts()
    phrases = count_phrases(total, files, vendor)
    readme = next((p for p in (HERE / "ANC_README.md", HERE / "README.md") if p.is_file()), None)
    docs = [(OUT.parent / "main.tex", phrases["main.tex"])]
    if readme is not None:
        docs.append((readme, phrases["README"]))
    for doc, wanted in docs:
        if not doc.is_file():
            sys.exit(f"{doc} not found: cannot check the stated Lean line counts")
        text = " ".join(doc.read_text(encoding="utf-8").split())
        for w in wanted:
            if w not in text:
                sys.exit(f"{doc}: the Lean line counts are stale or reworded; expected the text\n"
                         f"    {w}\n(library: {total} lines in {files} files, {vendor} in Vendor.lean)")
    print(f"Lean line counts ({total} lines in {files} files, {vendor} in Vendor.lean, "
          f"{total - vendor} own) match " + ", ".join(d.name for d, _ in docs))


# Phrases citing the paper, by document; {label} stands for the number of \label{label}.
_ANC = ["every other Lean name in the tables of the paper's Appendix {app:lean}",
        "the paper's Appendix {app:lean} from the sources",
        "worked example at the start of §{sec:A}",
        "Theorem {thm:main} (every OBDD(∧) refutation, in every order)",
        "Theorem {thm:ext}(i) (every OBDD(∧,r) refutation)",
        "Theorem {thm:Dr} / the deterministic part of Corollary {cor:compile} (for label sequences), with the sub-critical, intermediate stopping line",
        "The paper's Appendix {app:lean} reproduces",
        "worked example at the start of the paper's §{sec:A}",
        "this sentence or the paper's §{sec:formal} disagrees",
        "The paper's Appendix {app:lean} has tables mapping its statements to Lean names",
        "cited in §{sec:formal} and in the verification part of the paper's Appendix {app:lean} (its two tables",
        "the label forms of Theorem {thm:main} and Theorem {thm:ext}(i), shown in `lean_statements.pdf`,",
        "(the paper's Appendix {app:lean} shows the headline statements verbatim,",
        "Theorems {thm:main} and {thm:ext}(i), their form for every signing, and the statement about "
        "derivations of Theorem {thm:threshold}(i) for α > 1/(k−1).",
        "their basis is in the paper's Appendix {app:lean}.",
        "the paper's Appendix {app:lean} says which,",
        "two-colour identity of Remark {rem:equality} on small cases"]
_PUBLIC = ["lean_excerpt.tex (Appendix {app:lean})",
           "regenerates/checks Appendix {app:lean} from the Lean sources",
           "worked example in §{sec:A}",
           "cited in §{sec:formal} and in the verification part of the paper's Appendix {app:lean} (its two tables",
           "the label forms of Theorem {thm:main} and Theorem {thm:ext}(i), shown in",
           "(Appendix {app:lean} shows the headline statements verbatim,",
           "The paper's Appendix {app:lean} reproduces",
           "checks them against the paper's §{sec:formal},",
           "The paper's Appendix {app:lean} gives the basis of each result",
           "conclusion of Lemma {lem:giant}(a), a lemma of the paper",
           "every signing of them (Remark {rem:signs})",
           "The table follows the first table of Appendix {app:lean}",
           "| Theorem {thm:main}; Theorem {thm:ext}(i) |",
           "| Theorems {thm:struct} and {thm:structp}, for OBDD(∧) and OBDD(∧,r) |",
           "of which the R of Theorem {thm:structp} is the least",
           "| Theorem {thm:ext}(ii); Theorem {thm:Dsdd}; the SDD and d-SDNNF parts of Theorems {thm:struct} and {thm:structp} |",
           "| Theorem {thm:threshold}(i), the statement about derivations, α > 1/(k−1) |",
           "| Theorem {thm:threshold}(i), the statement about derivations, 1/(k(k−1)) < α ≤ 1/(k−1) |",
           "| The robust form of Theorem {thm:threshold}(i) (Section {sec:compile}: final label",
           "| Theorem {thm:threshold}(i) for derivations that build",
           "| Conditional on Lemma {lem:giant}(a), for every signing |",
           "The hypothesis of the second Theorem {thm:threshold}(i) row above",
           "which the cited theorems and Lemma {lem:giant}(a) supply",
           "This is the conclusion of Lemma {lem:giant}(a) in our model",
           "| Theorem {thm:threshold}(ii), α < 1/(k(k−1)) |",
           "| Theorem {thm:threshold}(ii), α = 1/(k(k−1)) | pen-and-paper (Remark {rem:equality});",
           "| Theorem {thm:final}, OBDDs |",
           "the transfer to our model (Lemma {lem:fps}) is formalized",
           "the conclusion of Lemma {lem:giant}(a). |",
           "| Theorem {thm:final}, for d-SDNNF",
           "| Corollary {cor:essential} (below α_orient(k) every clause is essential) |",
           "The second table of Appendix {app:lean} maps",
           "paragraph after the second table of Appendix {app:lean}",
           "Lemma {lem:giant} itself",
           "Theorem {thm:struct} as stated with Ω(·), only its explicit form, Theorem {thm:structp}, is in Lean",
           "the paper's Section {sec:random} (β = k − 5/4",
           "In the formal statement of Theorem {thm:threshold}(ii), which covers",
           "Theorems {thm:main} and {thm:ext}(i), their form for every signing, and the statement about "
           "derivations of Theorem {thm:threshold}(i) for α > 1/(k−1).",
           "two-colour identity of Remark {rem:equality} on small cases"]
_SUBMISSION = ["(checks Appendix {app:lean} against the packaged sources)",
               "a table in Section {sec:intro} gives the status of each theorem",
               "§{sec:formal} would need a link to the published ancillary files",
               "(refutations, Theorems {thm:main} and {thm:ext}; intermediate compilation, Theorem "
               "{thm:threshold}; the final representation, Theorem {thm:final})",
               "the structural criterion (Theorem {thm:struct})",
               "the worked example in Section {sec:A}"]
# The comments of the generated Audit.lean (see audit_text()); {label} as above. Audit.lean is not
# in cite_phrases(): its numbers are filled in from main.tex, and check_audit() compares it whole.
AUDIT_INTRO = ("Axiom audit for the paper's formal claims. GENERATED by lean_excerpt.py --audit from the "
               "verification tables of the paper's Appendix {app:lean} and the Lean sources; do not edit by hand (lean_excerpt.py --check "
               "fails if this file differs from what the script generates). Not part of the `ObddLB` "
               "library.")
AUDIT_CITED = ("-- Every Lean name cited in the paper's §{sec:formal} and in the verification part of its "
               "Appendix {app:lean} (the two tables and the text around them), in order of first citation. A name cited without its namespace "
               "stands for every declaration of the library with that name.")
AUDIT_EXTRA = ("-- Also audited: the label forms of Theorem {thm:main} and Theorem {thm:ext}(i), shown in "
               "the ancillary document, and five further statements of the library that the tables do "
               "not cite (variants of the compilation statements).")
_MAKE_PACKAGE = ["the worked example of Section {sec:A}",
                 "the worked example in Section {sec:A}"]


def cite_phrases():
    """(document, phrases) for each document of this layout that cites the paper."""
    if LAYOUT == "package":
        return [(HERE / "README.md", _ANC)]
    if LAYOUT == "artifact":
        return [(HERE.parent / "README.md", _PUBLIC)]
    return [(HERE / "ANC_README.md", _ANC), (HERE / "public_repo" / "README.md", _PUBLIC),
            (HERE / "README.md", _SUBMISSION), (HERE / "make_package.sh", _MAKE_PACKAGE)]


CITATION = re.compile(r"(?:Theorem|Lemma|Corollary|Proposition|Remark|Definition|Section|Appendix)s?"
                      r"\s+(?:\d+(?:\.\d+)?|[A-Z]\b)|§\s*\d+(?:\.\d+)?")
NUMBERED_ENVS = ("theorem", "lemma", "proposition", "corollary", "definition", "remark")


def tex_numbers(tex):
    """{label: number} for the sections and theorem-like environments of main.tex, numbered as
    LaTeX does: theorems share one counter, reset by each section; letters after \\appendix."""
    tex = re.sub(r"(?<!\\)%.*", "", tex)
    nums, sec, sub, thm, appendix, name, last = {}, 0, 0, 0, False, "0", None
    token = re.compile(r"\\(appendix)\b|\\(section|subsection)\{|\\begin\{([a-z*]+)\}|\\label\{([^}]*)\}")
    for m in token.finditer(tex):
        if m.group(1):
            appendix, sec = True, 0
        elif m.group(2) == "section":
            sec, sub, thm = sec + 1, 0, 0
            name = chr(ord("A") + sec - 1) if appendix else str(sec)
            last = name
        elif m.group(2) == "subsection":
            sub += 1
            last = f"{name}.{sub}"
        elif m.group(3):
            if m.group(3) in NUMBERED_ENVS:
                thm += 1
                last = f"{name}.{thm}"
            else:
                last = None  # equations, figures, lists: their labels are not checked
        elif last is not None:
            nums[m.group(4)] = last
            last = None
    return nums


def check_numbers():
    main = OUT.parent / "main.tex"
    if not main.is_file():
        sys.exit(f"{main} not found: cannot check the cited theorem numbers")
    nums = tex_numbers(main.read_text(encoding="utf-8"))
    if AUX.is_file():
        aux = dict(re.findall(r"\\newlabel\{([^}]*)\}\{\{([^}]*)\}", AUX.read_text(encoding="utf-8")))
        bad = [f"{l}: main.tex {n}, {AUX.name} {aux.get(l, 'missing')}"
               for l, n in nums.items() if aux.get(l) != n]
        if bad:
            sys.exit(f"{AUX} disagrees with {main.name} (stale: recompile with tectonic -k):\n    "
                     + "\n    ".join(bad))
        source = f"{main.name} and {AUX.name} agree"
    else:
        source = f"no {AUX.name}; numbered from {main.name}"
    docs = [(d, p) for d, p in cite_phrases() if d.is_file()]
    for doc, phrases in docs:
        text = " ".join(doc.read_text(encoding="utf-8").split())
        covered = []
        for p in phrases:
            missing = [l for l in re.findall(r"\{([^}]*)\}", p) if l not in nums]
            if missing:
                sys.exit(f"cite_phrases(): no numbered \\label {missing} in {main.name}")
            want = re.sub(r"\{([^}]*)\}", lambda m: nums[m.group(1)], p)
            spans = [(m.start(), m.end()) for m in re.finditer(re.escape(want), text)]
            if not spans:
                sys.exit(f"{doc}: a citation of the paper is stale or reworded; expected the text\n"
                         f"    {want}\n(from {p!r} in cite_phrases(), lean_excerpt.py)")
            covered += spans
        for m in CITATION.finditer(text):
            if not any(a <= m.start() and m.end() <= b for a, b in covered):
                sys.exit(f"{doc}: unregistered citation {m.group(0)!r} in\n"
                         f"    ...{text[max(0, m.start() - 60):m.end() + 40]}...\n"
                         "Add the phrase to cite_phrases() in lean_excerpt.py.")
    print(f"Cited statement numbers ({source}) match "
          + ", ".join(f"{d.parent.name}/{d.name}" for d, _ in docs))


# Audited in addition to the names cited in §sec:formal (fully qualified; each must exist).
AUDIT_EXTRA_NAMES = ["ObddLB.random_kcnf_obdd_size", "ObddLB.random_kcnf_obddr_size",
                     "ObddLB.random_kcnf_compile_above", "ObddLB.random_kcnf_compile_above_allsigns",
                     "ObddLB.random_kcnf_compile_dense_allsigns", "ObddLB.random_kcnf_dense_compile",
                     "ObddLB.GenEvent.compile_strong"]
# \texttt items of §sec:formal that look like Lean identifiers but are not declarations.
AUDIT_NOT_NAMES = {"ObddLB", "sorry", "propext", "Classical.choice", "Quot.sound", "_allsigns"}
_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|partial|unsafe|nonrec)"
                   r"\s+)*)(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([^\s:({\[]+)")


def lean_declarations():
    """Fully qualified names of the library's non-private declarations, read from the sources
    (namespace/section/end tracked line by line)."""
    names = []
    for f in [PROJECT / "ObddLB.lean"] + sorted(SRC.rglob("*.lean")):
        scopes = []
        for line in f.read_text(encoding="utf-8").splitlines():
            if m := re.match(r"^\s*namespace\s+(\S+)", line):
                scopes.append(m.group(1))
            elif re.match(r"^\s*(?:noncomputable\s+)?section\b", line):
                scopes.append(None)
            elif re.match(r"^\s*end\b", line) and scopes:
                scopes.pop()
            elif (m := _DECL.match(line)) and "private" not in m.group(1):
                names.append(".".join([s for s in scopes if s] + [m.group(2)]))
    return names


def audit_text():
    """The text of Audit.lean: #print axioms for every Lean name cited in §sec:formal of main.tex,
    resolved against the sources, then AUDIT_EXTRA_NAMES."""
    main = OUT.parent / "main.tex"
    tex = re.sub(r"(?<!\\)%.*", "", main.read_text(encoding="utf-8"))
    start = tex.index(r"\label{sec:formal}")
    sec = tex[start:tex.index(r"\section", start)]
    # The verification tables, at the end of Appendix A. Their absence is an error: without
    # them the audit would silently shrink to the few names of §sec:formal.
    if tex.count(r"\sublabel{app:tables}") != 1:
        sys.exit("main.tex: expected exactly one \\sublabel{app:tables} (the verification tables of "
                 "Appendix A, from which the axiom audit is generated)")
    start = tex.index(r"\sublabel{app:tables}")
    sec += tex[start:tex.index(r"\section", start)]
    decls = lean_declarations()
    cited = []
    for item in re.findall(r"\\texttt\{([^{}]*)\}", sec):
        item = item.replace(r"\_", "_")
        if (item in AUDIT_NOT_NAMES or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", item)
                or re.search(r"\.(?:md|lean|py|tex|txt|pdf)$", item)):  # not identifiers, or file names
            continue
        hits = [d for d in decls if d == item or d.endswith("." + item)]
        if not hits:
            sys.exit(f"main.tex: {item!r} is cited in the formal-verification section, but no declaration "
                     f"of {PROJECT} has this name (add it to AUDIT_NOT_NAMES if it is not a Lean name)")
        cited += [h for h in hits if h not in cited]
    for name in AUDIT_EXTRA_NAMES:
        if name not in decls:
            sys.exit(f"AUDIT_EXTRA_NAMES: no declaration {name} in {PROJECT}")
    extra = [n for n in AUDIT_EXTRA_NAMES if n not in cited]
    nums = tex_numbers(main.read_text(encoding="utf-8"))
    fill = lambda p: re.sub(r"\{([^}]*)\}", lambda m: nums[m.group(1)], p)
    comment = lambda p: textwrap.fill(fill(p)[3:], 96, initial_indent="-- ", subsequent_indent="-- ")
    lines = ["import ObddLB", "", textwrap.fill(fill(AUDIT_INTRO), 96, initial_indent="/-! "), "",
             "Run from this directory, after `lake build`:", "",
             "    lake env lean Audit.lean", "",
             "Each command must list no axioms other than `propext`, `Classical.choice`, `Quot.sound`.",
             "A `sorry` anywhere in a proof would show up here as `sorryAx`. -/", "",
             comment(AUDIT_CITED)]
    lines += [f"#print axioms {n}" for n in cited]
    lines += ["", comment(AUDIT_EXTRA)] + [f"#print axioms {n}" for n in extra]
    return "\n".join(lines) + "\n", len(cited) + len(extra)


def check_audit():
    audit = PROJECT / "Audit.lean"
    if not audit.is_file():
        return
    text, count = audit_text()
    if audit.read_text(encoding="utf-8") != text:
        sys.exit(f"{audit} is not what lean_excerpt.py --audit generates from main.tex §formal and the "
                 "sources: regenerate it")
    print(f"{audit.name} audits exactly the {count} names of the paper's formal-verification section "
          f"and AUDIT_EXTRA_NAMES")


def check_audit_count():
    """The READMEs record a run of the audit. The numbers they give for it must be the size of
    the audit that main.tex generates now: naming one more Lean declaration in the audited region
    of main.tex adds it to the audit, and the recorded runs are then out of date."""
    count = audit_text()[1]
    print(f"The generated axiom audit has {count} names")
    pats = (r"printed (\d+) lines", r"generated (\d+)-name audit", r"Audit\.lean`: (\d+) lines",
            r"\b(\d+) audited names")
    for path in (HERE / "ANC_README.md", HERE / "README.md"):
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        for pat in pats:
            for n in re.findall(pat, text):
                if int(n) != count:
                    sys.exit(f"{path.name} records an audit of {n} names, but main.tex now generates "
                             f"{count}: rerun the audit and update the record")


def check_ancillary():
    """lean_statements.tex (next to main.tex; not shipped in the arXiv package, where only its PDF
    is): every Lean name in its verification tables must be a declaration of the sources and must
    be audited, and it must name the pinned sources' size as main.tex does."""
    anc = OUT.parent / "lean_statements.tex"
    if not anc.is_file():
        return
    tex = re.sub(r"(?<!\\)%.*", "", anc.read_text(encoding="utf-8"))
    a, b = r"\section*{Verification tables}", r"\section*{The formal statements}"
    if tex.count(a) != 1 or tex.count(b) != 1 or tex.index(a) > tex.index(b):
        sys.exit(f"{anc}: expected the sections 'Verification tables' and 'The formal statements'")
    decls = lean_declarations()
    audited = set(re.findall(r"^#print axioms (\S+)$", audit_text()[0], re.M))
    count = 0
    for item in re.findall(r"\\texttt\{([^{}]*)\}", tex[tex.index(a):tex.index(b)]):
        item = item.replace(r"\_", "_")
        if (item in AUDIT_NOT_NAMES or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.']*", item)
                or re.search(r"\.(?:md|lean|py|tex|txt|pdf)$", item)):
            continue
        hits = [d for d in decls if d == item or d.endswith("." + item)]
        if not hits:
            sys.exit(f"{anc.name}: {item!r} is cited in the verification tables, but no declaration of "
                     f"{PROJECT} has this name")
        missing = [h for h in hits if h not in audited]
        if missing:
            sys.exit(f"{anc.name}: {missing} is cited in the verification tables but is not in the "
                     "generated axiom audit (cite it in the tables of main.tex too)")
        count += 1
    total, files, _ = lean_counts()
    size = f"{files} files, " + f"{total:,}".replace(",", "{,}") + " lines"
    if size not in tex:
        sys.exit(f"{anc.name}: expected the size of the Lean sources as '{size}'")
    print(f"{anc.name}: the {count} Lean names cited in its tables are declarations of the sources and are "
          "audited; the stated size matches")


def _imports(path):
    return re.findall(r"^import\s+(\S+)", path.read_text(encoding="utf-8"), re.M)


def challenge_facts():
    """Counts of the challenge package, made from its files: lines of its three Lean files (as
    `wc -l`), the theorems Comparator compares, and the theorems and definitions of Sanity.lean.
    These are separate from the counts of the ObddLB library (lean_counts)."""
    if not (CHALLENGE / "Challenge.lean").is_file():
        sys.exit(f"{CHALLENGE}: no challenge package here (give --challenge DIR)")
    n = lambda f: (CHALLENGE / f).read_bytes().count(b"\n")
    names = json.loads((CHALLENGE / "comparator.json").read_text(encoding="utf-8"))["theorem_names"]
    sanity = (CHALLENGE / "Sanity.lean").read_text(encoding="utf-8")
    return {"CHALLENGE_LINES": n("Challenge.lean"), "CHALLENGE_SANITY_LINES": n("Sanity.lean"),
            "CHALLENGE_SOLUTION_LINES": n("Solution.lean"), "CHALLENGE_THEOREMS": len(names),
            "CHALLENGE_SANITY_THEOREMS": len(re.findall(r"^(?:theorem|lemma)\s", sanity, re.M)),
            "names": names}


def check_challenge():
    """The challenge package must fit the library it is shipped with. Checked from the sources,
    without Lean: Challenge.lean imports only Mathlib and Sanity.lean only Challenge; Solution.lean
    imports modules of this library; the theorems Comparator compares are declarations of the
    library, are in the axiom audit, and are exactly the statements left as `sorry` in
    Challenge.lean; both Comparator configurations name the same theorems and axioms; the two
    packages name the same toolchain; the challenge requires the library at ../ObddLB and the
    library is there; and the line count that the challenge's README states for Challenge.lean is
    the file's. That the statements are equal as Lean terms is Comparator's check (check.sh),
    which needs Lean; test_package.sh runs it."""
    if LAYOUT == "research" and not option("--challenge") and not CHALLENGE.is_dir():
        return
    facts = challenge_facts()
    names = facts["names"]
    fail = lambda msg: sys.exit(f"{CHALLENGE}: {msg}")
    if _imports(CHALLENGE / "Challenge.lean") != ["Mathlib"]:
        fail("Challenge.lean must import Mathlib and nothing else")
    if _imports(CHALLENGE / "Sanity.lean") != ["Challenge"]:
        fail("Sanity.lean must import Challenge and nothing else")
    sol = _imports(CHALLENGE / "Solution.lean")
    missing = [m for m in sol if not (PROJECT / (m.replace(".", "/") + ".lean")).is_file()]
    if not sol or missing or not all(m.startswith("ObddLB.") for m in sol):
        fail(f"Solution.lean must import modules of the library only; imports {sol}, not found {missing}")
    decls = lean_declarations()
    audited = set(re.findall(r"^#print axioms (\S+)$", audit_text()[0], re.M))
    for name in names:
        if decls.count(name) != 1:
            fail(f"comparator.json names {name}, declared {decls.count(name)} times in {PROJECT}")
        if name not in audited:
            fail(f"comparator.json names {name}, which is not in the generated axiom audit")
    ch = (CHALLENGE / "Challenge.lean").read_text(encoding="utf-8")
    stated = []
    scopes = []
    for line in ch.splitlines():
        if m := re.match(r"^\s*namespace\s+(\S+)", line):
            scopes.append(m.group(1))
        elif re.match(r"^\s*(?:noncomputable\s+)?section\b", line):
            scopes.append(None)
        elif re.match(r"^\s*end\b", line) and scopes:
            scopes.pop()
        elif m := re.match(r"^theorem\s+(\S+)", line):
            stated.append(".".join([s for s in scopes if s] + [m.group(1)]))
    sorries = len(re.findall(r"^\s*sorry\s*$", ch, re.M))
    # `sorry` as a word outside comments and strings would need a Lean parser; the build log is the
    # authority (test_package.sh requires exactly this many "declaration uses `sorry`" warnings).
    if sorries != len(names) or not set(names) <= set(stated):
        fail(f"Challenge.lean has {sorries} `sorry` bodies and states {stated}; comparator.json names {names}")
    other = json.loads((CHALLENGE / "comparator-nanoda.json").read_text(encoding="utf-8"))
    base = json.loads((CHALLENGE / "comparator.json").read_text(encoding="utf-8"))
    for key in ("challenge_module", "solution_module", "theorem_names", "permitted_axioms"):
        if other.get(key) != base.get(key):
            fail(f"comparator.json and comparator-nanoda.json differ in {key}")
    if sorted(base["permitted_axioms"]) != ["Classical.choice", "Quot.sound", "propext"]:
        fail(f"comparator.json permits the axioms {base['permitted_axioms']}")
    if (CHALLENGE / "lean-toolchain").read_text() != (PROJECT / "lean-toolchain").read_text():
        fail("lean-toolchain differs from the library's")
    if 'path = "../ObddLB"' not in (CHALLENGE / "lakefile.toml").read_text(encoding="utf-8").splitlines():
        fail('lakefile.toml must require ObddLB with path = "../ObddLB"')
    if LAYOUT != "research" and (CHALLENGE.parent / "ObddLB").resolve() != PROJECT.resolve():
        fail(f"../ObddLB is not the library {PROJECT}")
    readme = " ".join((CHALLENGE / "README.md").read_text(encoding="utf-8").split())
    want = f"Imports only Mathlib. {facts['CHALLENGE_LINES']} lines:"
    if want not in readme:
        fail(f"README.md does not state the size of Challenge.lean as '{want}'")
    want = f"{facts['CHALLENGE_SANITY_THEOREMS']} theorems about"
    if want not in readme:
        fail(f"README.md does not state the theorems of Sanity.lean as '{want}'")
    print(f"{CHALLENGE.name}: Challenge.lean ({facts['CHALLENGE_LINES']} lines, imports Mathlib only) states "
          f"the {len(names)} theorems of comparator.json, each declared once in the library and audited; "
          f"Sanity.lean ({facts['CHALLENGE_SANITY_LINES']} lines, {facts['CHALLENGE_SANITY_THEOREMS']} "
          f"theorems) imports Challenge only; Solution.lean ({facts['CHALLENGE_SOLUTION_LINES']} lines) "
          f"imports {len(sol)} library modules")


def pdf_facts():
    """SHA-256, creation date and its Unix time (the SOURCE_DATE_EPOCH that reproduces it) of the
    committed main.pdf next to main.tex. Tectonic writes the date in UTC inside a compressed stream."""
    pdf = OUT.parent / "main.pdf"
    data = pdf.read_bytes()
    dates = set(re.findall(rb"/CreationDate\s*\(D:(\d{14})([^)]*)\)", data))
    for m in re.finditer(rb"stream\r?\n", data):
        try:
            chunk = zlib.decompress(data[m.end():data.find(b"endstream", m.end())])
        except zlib.error:
            continue
        dates |= set(re.findall(rb"/CreationDate\s*\(D:(\d{14})([^)]*)\)", chunk))
    if len(dates) != 1:
        sys.exit(f"{pdf}: expected one /CreationDate, found {sorted(dates)}")
    stamp, zone = dates.pop()
    if zone not in (b"Z", b"-00'00'", b"+00'00'", b"-00'00", b"+00'00", b""):
        sys.exit(f"{pdf}: creation date {stamp + zone!r} is not in UTC")
    when = datetime.strptime(stamp.decode(), "%Y%m%d%H%M%S").replace(tzinfo=timezone.utc)
    return {"PDF_SHA256": hashlib.sha256(data).hexdigest(), "PDF_EPOCH": str(int(when.timestamp())),
            "PDF_DATE": when.strftime("%Y-%m-%d %H:%M:%S UTC")}


def fill(path):
    """The text of a README template with its @NAME@ placeholders filled in: AUDIT_COUNT (lines of
    the generated Audit.lean), MODULE_COUNT (Lean modules other than the root, whose replay is
    checked), the facts of the committed PDF (pdf_facts), and the counts of the challenge package
    (challenge_facts: CHALLENGE_LINES, CHALLENGE_SANITY_LINES, CHALLENGE_SOLUTION_LINES,
    CHALLENGE_THEOREMS, CHALLENGE_SANITY_THEOREMS)."""
    total, files, vendor = lean_counts()
    values = {"AUDIT_COUNT": str(audit_text()[1]), "MODULE_COUNT": str(files - 1)}
    text = Path(path).read_text(encoding="utf-8")
    if "@CHALLENGE_" in text:
        values.update({k: f"{v:,}" for k, v in challenge_facts().items() if k != "names"})
    if "@PDF_" in text:
        values.update(pdf_facts())
    text = re.sub(r"@([A-Z0-9_]+)@", lambda m: values.get(m.group(1), m.group(0)), text)
    left = sorted(set(re.findall(r"@[A-Z0-9_]+@", text)))
    if left:
        sys.exit(f"{path}: unknown placeholders {left}")
    return text


# The blocks printed in the paper itself: the headline statements. Every other block is
# wrapped in \\ifleanfull ... \\fi; main.tex leaves that switch off, and the ancillary document
# lean_statements.tex turns it on and prints everything. A heading is printed in the paper if a
# block of its group is. Patterns are those of BLOCKS.
HEADLINE = {
    r"^/-- Every OBDD\(∧\) refutation of the formula",
    r"^/-- Every OBDD\(∧, r\) refutation of the formula",
    r"^/-- \*\*Main theorem, semantic form",
    r"^/-- \*\*Main theorem for OBDD\(∧, r\), semantic form",
    r"^/-- `w'` and `w` have the same supports",
    r"^/-- `E` holds for every signing of the supports",
    r"^/-- In every OBDD\(∧, r\) derivation from `F`, every line `e` that computes",
    r"^/-- \*\*Theorem `thm:threshold` \(i\) without labels for `α > 1/\(k−1\)`, for every signing",
}


def render(line):
    out = []
    for ch in line:
        if ord(ch) < 128:
            if ch == "$":
                sys.exit("unexpected '$' in Lean source")
            out.append(ch)
        elif ch in MATH:
            out.append("$" + MATH[ch] + "$")
        else:
            sys.exit(f"no rendering for non-ASCII character {ch!r} (U+{ord(ch):04X})")
    return "".join(out)


def build():
    parts = ["% GENERATED by lean_excerpt.py (tools/ in the repository, anc/ in the ancillary",
             "% files) from the ObddLB sources.",
             "% Do not edit by hand; rerun the script.",
             "% Blocks between \\ifleanfull and \\fi are printed only in the ancillary document.", ""]
    missing = HEADLINE - {pattern for _, _, pattern, _ in BLOCKS}
    if missing:
        sys.exit(f"HEADLINE patterns not in BLOCKS: {sorted(missing)}")
    items = []  # (printed in the paper?, lines)
    for i, (heading, fname, pattern, mode) in enumerate(BLOCKS):
        if heading is not None:
            # A run-in \paragraph followed directly by a listing is lost (listings resets
            # \everypar), so headings are typeset as their own bold line.
            group = []
            for h, _, pat, _ in BLOCKS[i + 1:]:
                if h is not None:
                    break
                group.append(pat)
            items.append((any(pat in HEADLINE for pat in group),
                          [f"\\par\\medskip\\noindent{{\\raggedright\\textbf{{{heading}.}}\\par}}\\nobreak"]))
            continue
        body = ["\\begin{leanlisting}"] + [render(l) for l in extract(fname, pattern, mode)]
        if mode == "stmt":
            body.append("  -- (proof omitted)")
        if mode == "sig":
            body.append("  -- (fields omitted)")
        body.append("\\end{leanlisting}")
        items.append((pattern in HEADLINE, body))
    full = False  # inside \ifleanfull ... \fi
    for head, lines in items:
        if head and full:
            parts.append("\\fi")
        if not head and not full:
            parts.append("\\ifleanfull")
        full = not head
        parts.extend(lines)
    if full:
        parts.append("\\fi")
    return "\n".join(parts) + "\n"


if __name__ == "__main__":
    if "--audit" in sys.argv:  # print the generated Audit.lean to stdout
        sys.stdout.write(audit_text()[0])
        sys.exit(0)
    if "--fill" in sys.argv:  # print a README template with its placeholders filled in
        sys.stdout.write(fill(option("--fill")))
        sys.exit(0)
    if "--pdf-epoch" in sys.argv:  # print the SOURCE_DATE_EPOCH of the committed main.pdf
        print(pdf_facts()["PDF_EPOCH"])
        sys.exit(0)
    text = build()
    if "--check" in sys.argv:
        if not OUT.exists() or OUT.read_text(encoding="utf-8") != text:
            sys.exit(f"{OUT} is stale: rerun {Path(__file__).name}")
        print(f"{OUT.name} matches the Lean sources")
        check_counts()
        check_numbers()
        check_audit()
        check_audit_count()
        check_ancillary()
        check_challenge()
    else:
        OUT.write_text(text, encoding="utf-8")
        print(f"wrote {OUT}")
