# OBDD(∧) lower bounds for random k-CNF: paper and Lean formalization

[![Lean build and axiom audit](https://github.com/sanagnos/obdd-random-kcnf/actions/workflows/lean-ci.yml/badge.svg)](https://github.com/sanagnos/obdd-random-kcnf/actions/workflows/lean-ci.yml)

Artifact for the paper

> Stelios Anagnostopoulos. *Exponential OBDD Lower Bounds for Random k-CNFs in Every Variable
> Order: Refutations and Compilation.* 2026. (Preprint; the arXiv identifier will be added here.)

**Main theorem.** Take any k ≥ 3 and any constant clause density α > 0. There is a constant
c = c(k, α) > 0 such that, with probability tending to 1, every OBDD(∧) refutation of a random
k-CNF with ⌊αn⌋ clauses, in every variable order, has a line whose OBDD has more than 2^{cn}
nodes (counting the two sinks). The same holds for
OBDD(∧,r): several orders, with reordering. Both statements are machine-checked here end to
end, for refutations whose lines are OBDDs.

    ObddLB/         Lean 4 + Mathlib project (toolchain and Mathlib pinned)
      Audit.lean      the axiom audit (not part of the library)
    ObddChallenge/  one file to read (Challenge.lean), one command to run (bash check.sh):
                    the headline statements, compared with ObddLB by Comparator
    paper/          main.tex, lean_excerpt.tex (Appendix A), main.pdf, main.aux
                    lean_statements.tex, lean_statements.pdf: the formal statements and
                    definitions, with a reading guide (the ancillary document)
    tools/          lean_excerpt.py: regenerates/checks Appendix A from the Lean sources
                    example_check.py: brute-force check of the worked example in §3
                    twocolour_check.py: exact check of the two-colour identity of Remark D.11 on small cases
    .github/        CI: build, axiom audit, appendix, line-count and theorem-number check

The paper also ships this Lean project as arXiv ancillary files. Paths differ: in this
repository it is `ObddLB/` and these instructions are `README.md`; in the ancillary files it
is `anc/ObddLB/` and the instructions are `anc/README.md`; likewise `ObddChallenge/` is
`anc/ObddChallenge/` there. The commands are the same, run from inside the project directory.

## Build

Requires [elan](https://github.com/leanprover/elan), `git`, and network access for the
first build. The toolchain (Lean v4.34.1) is pinned in `ObddLB/lean-toolchain`, and Mathlib
in `ObddLB/lake-manifest.json`.

    cd ObddLB
    lake exe cache get    # prebuilt Mathlib for the pinned commit (several GB)
    lake build            # a few minutes after the cache

Do not run `lake update`: it would move the pinned dependencies.

## Axiom audit

    cd ObddLB
    lake env lean Audit.lean

prints one line per audited declaration, 94 in all. Each must list no axioms other than
`propext`, `Classical.choice` and `Quot.sound`. A `sorry` would show up as `sorryAx`.

`Audit.lean` is generated, not kept by hand. It has a `#print axioms` line for every Lean name
cited in §9 and in the verification part of the paper's Appendix A (its two tables and the text
around them; a name cited without its namespace stands for every declaration with that name),
then seven further statements: the label forms of Theorem 1.1 and Theorem 1.3(i), shown in
`paper/lean_statements.pdf`, and five variants of the compilation statements. `tools/lean_excerpt.py --check` (below) regenerates it
from `paper/main.tex` and the sources and fails if the file differs.

CI (`.github/workflows/lean-ci.yml`) runs on every push:
1. it installs elan v4.2.4 from the release binary, checked against a pinned SHA-256; elan
   installs the toolchain named in `ObddLB/lean-toolchain` (Lean v4.34.1);
2. it downloads Mathlib's compiled files for the pinned commit (`lake exe cache get`) and builds
   ObddLB;
3. it runs the audit and requires one line per `#print axioms` of `Audit.lean`
   (94), each naming only the three axioms above;
4. it replays every declaration of each of the 42 ObddLB modules in the Lean kernel with
   `leanchecker` (part of the Lean toolchain), one module per call:
   `lake env leanchecker -v ObddLB.Random.Main`, and so on. This re-checks our declarations
   against the environment of their imports, independently of the elaborator that produced
   them. It does not replay Mathlib (no `--fresh`): Mathlib's declarations are taken as they are
   in its compiled files. (One call for all modules replays them in parallel, each with its own
   copy of the Mathlib environment, and needed more than 11.7 GB; one module per call needed at most
   2.4 GB and at most 18 s, in a run at these sources on 2026-11-10.);
5. it runs the Python checks below, and checks that the repository holds exactly two PDFs;
6. in a second job it builds `ObddChallenge` (see "One file to read, one command to run" below):
   `Challenge` and `Sanity` with Mathlib alone, then `Solution`, which imports the proofs. It
   does not run the comparison itself on a push.

**Trust chain.** A reader who accepts the machine-checked claims trusts the Lean 4 kernel
(v4.34.1); Mathlib at the commit pinned in `ObddLB/lake-manifest.json`, whose compiled files CI
takes from the Mathlib cache and does not re-check (the build elaborates, and leanchecker
replays, our declarations, not Mathlib's; the Comparator check below, which CI does not run on a
push, does re-check in the kernel the part of Mathlib that its statements depend on); that the
statement of each named Lean theorem, with the definitions it uses, says what the paper claims
(Appendix A shows the headline statements verbatim, `paper/lean_statements.pdf` all of them);
and, for the results marked "conditional" below, the named
hypotheses, which the formal statements assume and which are proved only in the literature or
on paper.

## One file to read, one command to run (`ObddChallenge/`)

`ObddChallenge/` is a second, small Lean package beside `ObddLB/`. It is for a reader who
wants to see what has been proved without reading the library. Its files are not part of the
library and are not in its line counts.

**Read one file:** `ObddChallenge/Challenge.lean` (470 lines; it imports only
Mathlib). It holds every definition that 4 statements depend on, and those
statements with `sorry` in place of their proofs:
Theorems 1.1 and 1.3(i), their form for every signing, and the statement about derivations of Theorem 1.4(i) for α > 1/(k−1).
`Sanity.lean` (274 lines, 16 theorems) evaluates the
definitions on small explicit objects. These two files build with Mathlib alone.

**Run one command**, in `ObddChallenge`:

    bash check.sh

It ends with the line `Your solution is okay!` and exit code 0. Before the first run:

    lake exe cache get        # this package has its own .lake: about 8 GB more on disk
    NANODA=1 bash tools.sh    # builds the checking tools at pinned commits, about 3 minutes

`check.sh` first builds `Solution` and the library `ObddLB` beside it with an ordinary
`lake build` (a few minutes on the first run), because Comparator's sandbox may not write to the
library's build directory; then it runs Comparator.

The check needs Linux with a systemd user session and Landlock, `git`, Go and (for nanoda)
`cargo`, and about 7 GB of memory. `ObddChallenge/README.md` has the details.

**What the check establishes.** The tool is Comparator (https://github.com/leanprover/comparator).
It builds `Challenge.lean` and the library separately and exports, from each, the
4 theorems and everything they depend on. Then it checks three things. Each
theorem has the same statement on both sides, and every constant that the statements depend on,
directly or through other constants, is the same on both sides; so `ObddLB` proves exactly the
statements of `Challenge.lean`, over exactly its definitions. The proofs use no axiom other than
`propext`, `Quot.sound` and `Classical.choice`. And the Lean kernel accepts the exported proofs
together with everything they depend on, the part of Mathlib they use included. With

    NANODA=1 bash check.sh

a second kernel, nanoda (https://github.com/ammkrn/nanoda_lib, written independently in Rust),
checks the same export.

**What it does not establish.** The check compares Lean with Lean. Whether `Challenge.lean` says
what the paper says is for a reader to judge, and no tool checks it. To help, the section
"Differences from the paper's statements" of `ObddChallenge/README.md` lists every difference in
form that we know of. The check covers these 4 statements only; for the other results,
the table under "What is and is not formalized" gives the basis.

CI does not run this check on a push. It builds `Challenge`, `Sanity` and `Solution` (job
`challenge`), but the comparison needs a systemd user session, Landlock and about 7 GB of
memory, and has not been run on a GitHub-hosted runner; the workflow has a step for it that runs
only when the workflow is started by hand, and that step is untested. The check was run
locally: the record is in `ObddChallenge/README.md`.

## Statement fidelity

The paper's Appendix A reproduces the headline statements, and `paper/lean_statements.pdf` every
top-level statement and every definition they use, with a reading guide; both are cut verbatim
from the sources, as one generated file, `paper/lean_excerpt.tex`. To check that it is current (Python 3, no dependencies):

    python3 tools/lean_excerpt.py --src ObddLB --out paper/lean_excerpt.tex --check

The same command recounts the Lean library's lines and checks them against the paper's §9, and
checks that `ObddLB/Audit.lean` is what it generates. It also checks that the theorem numbers
cited in this README are the paper's: it numbers the statements of `paper/main.tex` and
compares them with the compiled `paper/main.aux`.

`paper/main.pdf` is the frozen build of the paper (the only other PDF is the ancillary
`paper/lean_statements.pdf`), SHA-256
`541ddb635049b9f3f5e39446c63a31424d7e64a7718bc33715e2412d3e099f02`. Tectonic 0.17.0 (its prebuilt dynamically linked binary needs system libraries such as
libgraphite2; the statically linked build needs none) reproduces
it byte for byte from the sources, starting from the committed `paper/main.aux`:

    cd paper && SOURCE_DATE_EPOCH=1796377815 tectonic -k -o OUTDIR main.tex

(OUTDIR any other directory; the epoch is the build's creation date, 2026-12-04 09:50:15 UTC).

`python3 -I tools/example_check.py` recomputes every number of the worked example in §3 by
exhaustive enumeration and ends with `RESULT: PASS`. `python3 -I tools/twocolour_check.py` is the
exact check of the two-colour identity of Remark D.11 on small cases; it succeeds if its exit code is 0.

## What is and is not formalized

The paper's Appendix A gives the basis of each result, in one of three kinds. **Lean end to end**: the
formal statement has no hypothesis beyond those of the paper's statement. **Conditional**:
the formal statement has one or two more hypotheses, each of one of two kinds: a theorem from the
literature, stated in its own random model, with the transfer to our model formalized; or the
conclusion of Lemma 8.2(a), a lemma of the paper stated in our model, whose proof from the
literature is pen-and-paper. **Pen-and-paper**: everything else. "Every signing" means that the
formal statement holds, with probability tending to 1 over the supports, simultaneously for
every signing of them (Remark D.7).

The table follows the first table of Appendix A (Lean names in the namespace `ObddLB`):

| Result | Basis | Lean statement | Hypothesis of the machine check |
|---|---|---|---|
| Theorem 1.1; Theorem 1.3(i) | Lean end to end, and for every signing | `random_kcnf_obdd_size_semantic`, `random_kcnf_obddr_size_semantic`; `random_kcnf_obdd_size_allsigns` | none |
| Theorems 1.2 and D.3, for OBDD(∧) and OBDD(∧,r) | Lean end to end | `criterion_obdd`, `criterion_obddr`, for every integer R ≥ max(1, (k(β+1)−2β)/(β−1)), of which the R of Theorem D.3 is the least | none |
| Theorem 1.3(ii); Theorem 6.2; the SDD and d-SDNNF parts of Theorems 1.2 and D.3 | pen-and-paper | | |
| Theorem 1.4(i), the statement about derivations, α > 1/(k−1) | Lean end to end, and for every signing | `random_kcnf_labelfree_above_allsigns`, with some d in (1/(k−1), α): every line whose function is ⋀F is preceded by a line with 2^r ≤ N + 2, r > cn, that does not compute ⋀F and whose label has hereditary density at most d (`LabelFreeCompileEvent`) | none |
| Theorem 1.4(i), the statement about derivations, 1/(k(k−1)) < α ≤ 1/(k−1) | Conditional on Lemma 8.2(a), for every signing | `random_kcnf_labelfree_dense_allsigns` | For a constant d > 1/(k−1), with probability tending to 1, some set of clause positions has more than d times as many positions as the union of its supports has variables. This is the conclusion of Lemma 8.2(a) in our model, which holds for every α > 1/(k(k−1)). It is not a theorem of the literature; its proof from Behrisch, Coja-Oghlan and Kang (2014), Thm. 1 and Cor. 2, is pen-and-paper. |
| The robust form of Theorem 1.4(i) (Section 8: final label with a part of density more than d) | Lean end to end, and for every signing | `random_kcnf_dense_compile_allsigns` | none |
| Theorem 1.4(i) for derivations that build ⋀F (a special case), α > 1/(k−1) | Lean end to end, and for every signing | `random_kcnf_compile_above_inter_allsigns`, with some d in (1/(k−1), α) | none |
| The same, 1/(k(k−1)) < α ≤ 1/(k−1) | Conditional on Lemma 8.2(a), for every signing | `random_kcnf_compile_dense_inter_allsigns` | The hypothesis of the second Theorem 1.4(i) row above. |
| Theorem 1.4(ii), α < 1/(k(k−1)) | Conditional on the component bound, for every signing | `random_kcnf_poly_compile_allsigns` | For a constant K, with probability tending to 1, every connected component of H_k(n, ⌊αn⌋), the uniformly random set of ⌊αn⌋ distinct k-subsets of the variables, has at most K ln n vertices. This is Behrisch, Coja-Oghlan and Kang (2014), Thm. 10(i), for α < 1/(k(k−1)); they attribute it to Schmidt-Pruzan and Shamir (1985), which was not consulted. The transfer to our model is formalized. |
| Theorem 1.4(ii), α = 1/(k(k−1)) | pen-and-paper (Remark D.11); the formal statement of the row above does not cover the endpoint | | |
| Theorem 1.5, OBDDs | Conditional on two hypotheses, for every signing | `random_kcnf_final_obdd_fps_allsigns` | (1) For some δ > 0, with probability tending to 1, among ⌊αn⌋ independent uniform k-multisubsets of the variables, every nonempty set V of variables contains fewer than (1−δ)\|V\|. This is Fountoulakis, Panagiotou and Steger (2013), Thm. 2.2, in its own model, for α < α_orient(k); the transfer to our model (Lemma 8.5) is formalized for this reading of their model. (2) The hypothesis of the second Theorem 1.4(i) row above: the conclusion of Lemma 8.2(a). |
| Theorem 1.5, for d-SDNNF, SDD and structured DNNF | pen-and-paper | | |
| Corollary 8.8 (below α_orient(k) every clause is essential) | Conditional on one hypothesis, for every signing | `random_kcnf_essential_fps_allsigns`: for every clause position some assignment falsifies that clause and satisfies the clause at every other position (`EssentialEvent`) | Hypothesis (1) of the row for the final OBDD, two rows above; the second hypothesis of that row is not used. |

The densities 1/(k(k−1)) and α_orient(k) do not occur in the formal statements: they enter only
through the hypotheses of the conditional rows, which the cited theorems and Lemma 8.2(a) supply
on the stated ranges.

**Lemmas and intermediate statements.** The second table of Appendix A maps the lemmas and
intermediate statements to their Lean names; every one of them is in `Audit.lean`.

**Pen-and-paper** (not machine-checked): the pen-and-paper rows above, and the pen-and-paper
paragraph after the second table of Appendix A. That paragraph includes every statement about SDD, d-SDNNF or
structured DNNF lines; Lemma 8.2 itself, which imports limit theorems from the literature; and
the parts of statements in machine-checked rows beyond the forms stated there (for example, of
Theorem 1.2 as stated with Ω(·), only its explicit form, Theorem D.3, is in Lean).

**What the formal statements say.** The two refutation theorems use the parameters of the
paper's Section 7 (β = k − 5/4, ρ = 4/5, R = 4k − 5); the compilation and final-OBDD statements
choose β, ρ and R as in the paper's proofs (`rate_params`). The exported theorems state only
that some c > 0 exists and that the failure probability tends to 0. Their conclusion is
2^r ≤ N + 2 with r > cn, where N counts internal nodes, so the node counts include the two
sinks. In the compilation statements the line found is strictly before the last, its label
differs from the final label, and its label has hereditary density at most d; in the label-free
statement (`LabelFreeCompileEvent`) there is no designated final label, and the line found is
strictly before the line that computes ⋀F and does not itself compute ⋀F. A derivation is
an `ObddRDerivation`, in which every line carries its designated label; "builds ⋀F" means that
the last label is F. In the formal statement of Theorem 1.4(ii), which covers α < 1/(k(k−1)), for every signing there exist an order and a derivation building ⋀F in that order, with at most
n(1 + n^K′) internal nodes on each line for a constant K′ common to all signings. Whether the Lean definitions of the proof systems match the literature's is a
definitions check; `paper/lean_statements.pdf` shows them.

## Versions and corrections

Results marked pen-and-paper in the paper's verification table are not machine-checked. Corrections
are made promptly. Each released version is a git tag; corrections are recorded here and in
new arXiv versions, and earlier versions remain available.

- v1.0 (to be tagged with the first arXiv version): initial release.

## Licence

Code: Apache License 2.0 (`LICENSE`, `ObddLB/NOTICE`, `ObddChallenge/LICENSE`). `ObddLB/ObddLB/Random/Vendor.lean`
adapts Apache-2.0 code from [openai/math](https://github.com/openai/math), commit
`7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a`; see `ObddLB/LICENSE-openai-math` and
`ObddLB/NOTICE`. Paper: CC BY 4.0.

## Citation

See `CITATION.cff`.
