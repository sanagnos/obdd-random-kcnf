# ObddChallenge: what the Lean development proves, in one file

**Read one file: [`Challenge.lean`](Challenge.lean).** It imports only Mathlib. It contains
the definitions (clauses, OBDDs and their size, OBDD(∧) and OBDD(∧, r) refutations and
derivations, the random k-CNF model) and, at the end, four theorems stated with `sorry`:

| Paper | Name in `Challenge.lean` and in `ObddLB` |
|---|---|
| Theorem 1.1 | `ObddLB.random_kcnf_obdd_size_semantic` |
| Theorem 1.3 (i) | `ObddLB.random_kcnf_obddr_size_semantic` |
| Theorems 1.1 and 1.3 (i), for every signing | `ObddLB.random_kcnf_obdd_size_allsigns` |
| Theorem 1.4 (i), the statement about derivations, for α > 1/(k−1) | `ObddLB.random_kcnf_labelfree_above_allsigns` |

**Then run one command**, from this directory:

    bash check.sh

It ends with `Your solution is okay!` and exit code 0 if the library `../ObddLB` proves
exactly these four statements, over exactly these definitions, with no axioms beyond
`propext`, `Quot.sound` and `Classical.choice`, and the Lean kernel accepts the proofs.
`NANODA=1 bash check.sh` also checks the proofs with a second, independent kernel
([nanoda](https://github.com/ammkrn/nanoda_lib), written in Rust).

Before the first run (Linux with systemd and Landlock; `elan`, `git`, Go; `cargo` for nanoda):

    lake exe cache get        # Mathlib's compiled files, about 8 GB
    NANODA=1 bash tools.sh    # builds the checking tools into ./.tools, about 3 minutes

The check needs about 7 GB of memory and takes about one minute once everything is built.
The first run also builds `Challenge`, and `check.sh` itself first builds `Solution` and the
library `../ObddLB` outside Comparator's sandbox (a few minutes): the sandbox may not write to
`../ObddLB/.lake`, so without that step the check fails on a fresh checkout with "permission
denied".

This sequence was run on a machine other than the one the development was written on (Ubuntu
24.04, kernel 7.0, 8 cores, 30 GB, Landlock ABI 8), from a clean checkout in the repository
layout with `ObddLB` never built: `lake exe cache get`, `NANODA=1 bash tools.sh`,
`bash check.sh`, `NANODA=1 bash check.sh`. Both checks ended with `Your solution is okay!` and
exit code 0, the second with `nanoda kernel accepts the solution` and `Lean default kernel
accepts the solution`. The build of `Challenge` printed 10 warning lines. The longer record below is of an earlier run on a machine where `ObddLB`
was already built.

To read without running anything: `Challenge.lean` and the section
[Differences from the paper's statements](#differences-from-the-papers-statements) below.

## What is in this directory

| File | Role |
|---|---|
| `Challenge.lean` | The statements. Imports only Mathlib. 470 lines: 25 definitions (18 `def`, 4 `structure`, 2 `abbrev`, 1 `instance`), 4 short proved lemmas (see "Why the challenge has four proofs"), and the 4 theorems with `sorry`. |
| `Sanity.lean` | 16 theorems about 10 explicit objects, showing that the definitions mean what they say: explicit OBDD(∧) and OBDD(∧, r) refutations of `{{x₀}, {¬x₀}}`, an OBDD for `x₀ ∧ x₁` of size 2, a derivation with labels, the number of clauses in the model. Imports only `Challenge`. |
| `Solution.lean` | Three `import` lines: the modules of `ObddLB` that prove the four theorems. |
| `comparator.json`, `comparator-nanoda.json` | The configuration of the check: the two modules, the four names, the three permitted axioms. |
| `check.sh`, `tools.sh` | The one command, and the script that builds its tools at pinned commits. |

`Challenge` and `Solution` define the same names, so no Lean file can import both. That is how
the check is meant to work: the two are compared as separate environments.

## What the check establishes, and how

The tool is [Comparator](https://github.com/leanprover/comparator) (Lean FRO), the judge used
for challenge/solution pairs such as leanprover-community/riemann-hypothesis. Its steps, from
its README and its source (`Main.lean`, `Comparator/Compare.lean` at tag v4.34.0):

1. Build `Challenge` and `Solution` with `lake`, each inside a `landrun` sandbox.
2. Export, with `lean4export`, the four theorems and every constant they depend on, from each.
3. Compare. For each of the four names, the theorem's statement (name, universe parameters,
   type) must be equal in the two exports. Then every constant that occurs in those
   statements, and every constant that occurs in the type or the body of one of those, and so
   on, must be the same constant in both: same kind, same type, same body, and for inductive
   types the same constructors and recursors. So a definition in `Challenge.lean` cannot
   differ from the one the proofs use without the check failing.
4. Check that the four proofs in `Solution` depend on no axiom outside the permitted three.
5. Replay the exported `Solution` environment in the Lean kernel, and in each external kernel.

**Negative controls** (2026-11-26, each a one-line change to `Challenge.lean`, reverted after):

| Change | Comparator's answer |
|---|---|
| In `SemSizeEventR`, `N + 2` becomes `N + 3` | `Const does not match between challenge and target 'ObddLB.SemSizeEventR'` |
| In Theorem 1.1, `3 ≤ k` becomes `2 ≤ k` | `Challenge and solution theorem statement do not match: 'ObddLB.random_kcnf_obdd_size_semantic'` |
| In `ObddRDerivation`, the premises of a conjunction no longer share an order | `Const does not match between challenge and target 'ObddLB.ObddRDerivation.mk'` |

A fourth change (swapping `hi` and `lo` in `OBDD.step`) did not compile, because a proof in
`Challenge.lean` depends on it, so it tested nothing.

**Record of the passing run** (2026-11-26; 16 GB, 8 cores, WSL2, Linux 6.18, Landlock ABI 7;
Lean v4.34.1, Mathlib d13f23b; `ObddLB` with its 43 files as shipped with this package): `bash check.sh` and
`NANODA=1 bash check.sh` both exit 0 with `Your solution is okay!`; with nanoda the output
has `nanoda kernel accepts the solution` and `Lean default kernel accepts the solution`.
Wall time 44 to 72 s; the largest process used 6.6 GB. The export of `Solution` is 110 MB:
14,282 theorems, 5,187 definitions, 607 inductive types, 19 opaque constants, the 4 quotient
constants and the 3 axioms, of which 336 theorems are in `ObddLB`. Run directly on that export,
`nanoda_bin` (0da9f98, 4 threads) printed `Checked 21401 declarations with no typechecker
errors, 1 pretty printer errors: ["Unable to print axioms"]` in 3.7 s. The pretty-printer
message is about printing, not about checking.

**What the check does not establish.**

- That `Challenge.lean` says what the paper says. That is for a reader to judge; the next
  section lists every difference in form that we know of.
- Anything about the other results of the paper (Theorems 1.2, 1.4 (ii), 1.5, the
  corollaries, and Theorem 1.4 (i) at densities α ≤ 1/(k−1)). Appendix A of the paper gives
  their basis.
- Sandboxing matters when the solution comes from an untrusted party. Here both sides are
  ours. On the test machine `landrun` warned that two of its newer restrictions (UNIX-socket
  paths, UDP) need Landlock ABI 9 and 10 and were not enforced; `check.sh` blocks AF_UNIX
  sockets with systemd, as Comparator's README asks.
- Versions. Comparator has no tag for Lean v4.34.1, so `tools.sh` builds its v4.34.0 sources
  with v4.34.1 (they build unchanged). Upstream has since moved the tool into Lean itself
  (`lake comparator`, from v4.35.0); this project is pinned to v4.34.1, so it uses the
  standalone tool.

## Why the challenge has four proofs

The function of an OBDD is defined by `OBDD.eval`, a recursion whose termination proof is
part of the definition. That proof uses three small lemmas (`OBDD.step_ord`,
`OBDD.pos_lt_Kmax`, `OBDD.meas_step`), and Comparator compares everything a definition
depends on, proofs included. So `Challenge.lean` carries these three lemmas with their
proofs, copied from `ObddLB/Random/ObddSize.lean`. None is `sorry`, and none is a headline
statement.

The fourth, `Kmax_unfold`, is technical. Lean names the auxiliary lemmas inside a proof by a
counter, and for `OBDD.pos_lt_Kmax` the counter depends on whether `Kmax` was unfolded by
`simp` earlier in the build. In `ObddLB` it was, in another file. `Kmax_unfold` (with
`set_option Elab.async false`) reproduces that in a single file. Without it the two proofs of
`OBDD.pos_lt_Kmax` are the same up to the name of one auxiliary lemma (`_proof_1_2` against
`_proof_1_1`), and Comparator rejects the pair on that name. `Kmax_unfold` occurs in no
statement.

## Why a sibling package

The challenge is a package beside `ObddLB`, not a file inside it, for three reasons. It
changes no existing file of the library. A module inside `ObddLB` that redefines
`ObddLB.OBDD` could be imported by mistake next to the real one, and would be counted and
replayed by the scripts that walk `ObddLB/`. And a reader can build `Challenge` and `Sanity`
with Mathlib alone, without building any proof.

## Differences from the paper's statements

Theorem numbers are those of the paper that this package accompanies. "Lean" means the statement in
`Challenge.lean`, which Comparator shows to be the statement proved in `ObddLB`. Items 1 to 9
apply to all four theorems. Where an item says two forms are equivalent or that one implies
the other, the argument is given; these arguments are on paper, not in Lean.

1. **The size bound is `∃ r : ℕ, c·n < r ∧ 2^r ≤ N + 2`.** The paper says "more than
   2^{cn} nodes (counting the two sinks)". The Lean form implies the paper's with the same
   `c`, since N + 2 ≥ 2^r > 2^{cn}. It is slightly stronger at a fixed `c`: it gives
   N + 2 ≥ 2^{⌊cn⌋+1}, a power of two. (Example: cn = 2.5 and N + 2 = 6 satisfies the paper's
   wording, as 6 > 2^{2.5}, but not the Lean form, as r ≥ 3 needs N + 2 ≥ 8.) Conversely the
   paper's form with `c` gives the Lean form with any c' < c for all large n (take
   r = ⌊cn⌋ > c'n), which is all that a statement "with high probability" needs.
2. **Sinks.** `N` is the number of internal nodes, and `+ 2` counts two sinks for every OBDD,
   including one that uses a single sink (the constant false has N = 0 and counts as 2).
3. **Unreachable nodes are counted.** `N` counts all internal nodes of the structure,
   reachable from the root or not (`Sanity.paddedFalse_spec`). OBDDs need not be reduced. The
   paper notes this in Appendix A; a bound for reachable nodes follows by deleting the
   unreachable ones from every line, which changes no line's function.
4. **An order is a map `pos : Fin n → ℕ`**, not a permutation. In an OBDD, `pos` strictly
   increases along every edge between internal nodes. Theorem 1.1 quantifies over injective
   `pos`. In OBDD(∧, r) each line has its own injective `ord j`.
5. **Lines are OBDDs; the rules are equalities of functions.** A line is justified if its
   function equals that of a clause of F, or the conjunction of the functions of two earlier
   lines (or, with reordering, the function of an earlier line). No rule is recorded, a line
   may be justified in more than one way, and the two premises of a conjunction may be the
   same line. A refutation has `len + 1 ≥ 1` lines and its last line computes the constant
   false.
6. **The formula is the set of distinct clauses** (`formulaOf w`), as in the paper's §2.
7. **The random model.** A clause is a k-subset of `Fin n` with a sign for each of its
   variables (2^k·C(n,k) clauses, `Sanity.clause_card`); a formula is a tuple of
   m = ⌊αn⌋ clauses (natural-number floor); `favg` is the average over all tuples
   (`Sanity.favg_indicator`). For n < k there are no clauses, the space of tuples is empty when
   m > 0, and `favg` is then 0 by Lean's convention for division by zero. This affects finitely
   many n.
8. **"With high probability"** is `Tendsto (fun n => favg (fun w => if E w then 0 else 1))
   atTop (nhds 0)`: the probability that the event fails tends to 0. The constant `c` is
   chosen before `n`, and the event quantifies over all orders and all refutations at once,
   as in the paper.
9. **Constants are not exported.** The theorems state `∃ c > 0`. The paper's proofs give
   explicit constants and a failure bound; these are inside the Lean proofs only.
10. **Theorem 1.1 is vacuous for satisfiable F**, in the paper and in Lean: a satisfiable
    formula has no refutation.
11. **Theorem 1.3 (i): "share an order" is equality of the maps `ord i₁ = ord i₂`**, which is
    stricter than equality of the induced linear orders. The paper's Appendix A argues that
    nothing is lost (re-encode each order by ranks); that argument is not in Lean. As in the
    paper's §6.1, the conclusion of a conjunction may be in any order. A reordering line may
    also keep the order of its premise.
12. **Theorem 1.3: the paper's constant c′ serves parts (i) and (ii) together.** The Lean
    theorem is part (i) alone, with its own `c`. Part (ii) (SDD, d-SDNNF) is pen-and-paper.
13. **The every-signing theorem** (`random_kcnf_obdd_size_allsigns`) is not a numbered
    theorem of the paper. It is the statement of Appendix A's note on Theorem 1.1 and of
    Remark D.7: with probability tending to 1 over the supports, Theorems 1.1 and 1.3 (i)
    hold for every signing, with one `c` for both. It implies the first two theorems of the
    table up to the choice of `c`; the three are separate theorems in `ObddLB`.
14. **Theorem 1.4 (i) is stated for α > 1/(k−1) only.** The paper's range is
    α > 1/(k(k−1)). For 1/(k(k−1)) < α ≤ 1/(k−1) the Lean statement in `ObddLB`
    (`random_kcnf_labelfree_dense_allsigns`) takes Lemma 8.2 (a) of the paper as a
    hypothesis; it is not in the challenge.
15. **Theorem 1.4 (i): the conjunct "F contains a subfamily of density greater than d" is
    not in the Lean statement.** The Lean statement exports `d < α` instead. The paper's
    Appendix A derives the conjunct from `d < α` on paper (the ⌊αn⌋ > dn clause positions lie
    on at most n variables and carry distinct clauses on the expansion event).
16. **Theorem 1.4 (i): `d` is existential, with 1/(k−1) < d < α.** In the proof
    d = (1/(k−1) + α)/2. The paper's last two sentences of (i) ("In particular…" and
    "Moreover, d can be prescribed…") are not in this statement.
17. **Theorem 1.4 (i): labels are data.** An `ObddRDerivation` carries a label for every
    line: `{C}` for an axiom, the union of the premises' labels for a conjunction, the
    premise's label for a reordering. The event quantifies over every such labelled
    derivation, so the conclusion holds for every consistent choice of labels. "Hereditary
    density at most d" is `∀ T ⊆ label j, |T| ≤ d·|vars(T)|`. "Computes ⋀F" is equality of
    functions with `CNFSat · (formulaOf w)`. "Preceded" is `j < e`, strictly.
18. **Theorem 1.4 (i): "for every signing"** is `AllSigns`: the event holds for every formula
    with the same supports as `w`, position by position. The probability is over `w`, and the
    event depends on its supports only. "Whether or not F is satisfiable" has no formal
    counterpart; the statement has no hypothesis about satisfiability.
19. **The paper has no numbered definitions.** The comments in `Challenge.lean` cite the
    paragraph of the paper that defines each notion.
