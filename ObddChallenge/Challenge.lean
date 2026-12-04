/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
(`Vendor.Clause`, `Vendor.clauseFintype` and `Vendor.favg` are from openai/math, Apache 2.0;
see `../ObddLB/ObddLB/Random/Vendor.lean` and `../ObddLB/LICENSE-openai-math`.)
-/
import Mathlib

/-!
# Challenge file: the headline theorems of the paper, stated with `sorry`

This file imports only Mathlib. It contains every definition that the four statements at
the end depend on, and nothing else. The statements are proved in the library `ObddLB`
(`../ObddLB`), under the same names. `comparator.json` and `check.sh` in this directory check
mechanically that the theorems proved there have exactly the statements written here, over
exactly these definitions.

Reading order: Part 1 (clauses), Part 2 (OBDDs), Part 3 (refutations and derivations), Part 4
(the random model), Part 5 (the events), Part 6 (the theorems). The paper has no numbered
definitions; each definition below cites the paragraph of the paper that defines it.

Every definition is a copy of the one in `ObddLB`, with the same `variable` lines, so that
both elaborate to the same term. The only proofs in this file are in Part 2: three short lemmas that
the termination proof of `OBDD.eval` uses, and one technical line (`Kmax_unfold`). `sorry`
occurs only in Part 6.
-/

/-! ## Part 1. Clauses and assignments (paper §2, "Clauses and lines")

Source: `ObddLB/Basic.lean`. -/

section Clauses

open Finset

namespace ObddLB

/-- A literal: a variable together with the Boolean value that satisfies it. -/
abbrev Lit (α : Type*) := α × Bool

/-- A clause: a finite set of literals. -/
abbrev Clause (α : Type*) := Finset (Lit α)

variable {α : Type*} [DecidableEq α]

/-- The variables of a clause: `vars(C)`. -/
def Clause.vars (C : Clause α) : Finset α := C.image Prod.fst

/-- The assignment `σ` satisfies the clause `C`. -/
def Clause.Sat (σ : α → Bool) (C : Clause α) : Prop := ∃ l ∈ C, σ l.1 = l.2

/-- The variables of a family of clauses: `vars(S)`. -/
def varsOf (S : Finset (Clause α)) : Finset α := S.biUnion Clause.vars

/-- The assignment `σ` satisfies every clause of `S`. As a function of `σ` this is `⋀ S`. -/
def CNFSat (σ : α → Bool) (S : Finset (Clause α)) : Prop := ∀ C ∈ S, C.Sat σ

end ObddLB

end Clauses

/-! ## Part 2. OBDDs, their size, and the function they compute (paper §2, "Cuts and
width" and "OBDD(∧) refutations")

Sources: `ObddLB/Greedy.lean` (`Kmax`), `ObddLB/Random/ObddSize.lean` (`OBDD` to `eval`),
`ObddLB/Random/Semantic.lean` (`fn`).

An order is a map `pos : α → ℕ`. An OBDD has internal nodes `Fin N`; the two sinks are
`Sum.inr false` and `Sum.inr true`. **The size is the field `N`, the number of internal
nodes**, reachable from the root or not. OBDDs need not be reduced. -/

section Obdd

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

variable [Fintype α]

/-- One more than the largest position. Used only as the bound in the termination proof of
`OBDD.eval`. -/
def Kmax (pos : α → ℕ) : ℕ := (univ.image pos).sup id + 1

/- Technical, and not part of any statement. In `ObddLB`, `Kmax` is defined in one file and
first unfolded by `simp` in the same file, before `OBDD.pos_lt_Kmax` (in a later file) unfolds
it again. The next two lines reproduce that order of events here. Without them the proof term
of `OBDD.pos_lt_Kmax` below would name its auxiliary lemma `_proof_1_2` where `ObddLB` has
`_proof_1_1`, and the comparison would fail on that name. The two linter options only silence
warnings about the section variable `[DecidableEq α]`, which this lemma does not use; they change
no term. -/
set_option linter.unusedSectionVars false in
set_option linter.unusedDecidableInType false in
set_option Elab.async false in
theorem Kmax_unfold (pos : α → ℕ) : Kmax pos = (univ.image pos).sup id + 1 := by simp only [Kmax]

end ObddLB

end Obdd

section ObddSize

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- An ordered binary decision diagram with respect to `pos`: node `i` tests the variable
`var i` and goes to `lo i` if it is false and to `hi i` if it is true; `pos` strictly
increases along every edge between internal nodes. -/
structure OBDD (α : Type*) (pos : α → ℕ) where
  N : ℕ
  var : Fin N → α
  lo : Fin N → Fin N ⊕ Bool
  hi : Fin N → Fin N ⊕ Bool
  root : Fin N ⊕ Bool
  lo_ord : ∀ i j, lo i = Sum.inl j → pos (var i) < pos (var j)
  hi_ord : ∀ i j, hi i = Sum.inl j → pos (var i) < pos (var j)

namespace OBDD

variable {pos : α → ℕ} (B : OBDD α pos)

/-- The child selected by `z` at node `i`. -/
def step (i : Fin B.N) (z : α → Bool) : Fin B.N ⊕ Bool := if z (B.var i) then B.hi i else B.lo i

omit [DecidableEq α] [Fintype α] in
lemma step_ord (i : Fin B.N) (z : α → Bool) (j : Fin B.N) (h : B.step i z = Sum.inl j) :
    pos (B.var i) < pos (B.var j) := by
  unfold step at h
  split_ifs at h
  · exact B.hi_ord i j h
  · exact B.lo_ord i j h

omit [DecidableEq α] in
lemma pos_lt_Kmax (v : α) : pos v < Kmax pos := by
  have : id (pos v) ≤ (univ.image pos).sup id := le_sup (mem_image_of_mem pos (mem_univ v))
  simp only [Kmax, id] at this ⊢
  omega

/-- The induction measure: distance of a node's position to the top. -/
def meas : Fin B.N ⊕ Bool → ℕ
  | Sum.inl i => Kmax pos - pos (B.var i)
  | Sum.inr _ => 0

omit [DecidableEq α] in
lemma meas_step (i : Fin B.N) (z : α → Bool) : B.meas (B.step i z) < B.meas (Sum.inl i) := by
  have hi := pos_lt_Kmax (pos := pos) (B.var i)
  cases h : B.step i z with
  | inl j =>
    have := B.step_ord i z j h
    have hj := pos_lt_Kmax (pos := pos) (B.var j)
    simp only [meas]
    omega
  | inr b =>
    simp only [meas]
    omega

/-- Evaluation of a node by following steps; it terminates because `pos` increases
along every edge. A sink `b` evaluates to `b`; node `i` evaluates to its `hi` child if
`z (var i)` is true and to its `lo` child otherwise. -/
noncomputable def eval [Fintype α] (u : Fin B.N ⊕ Bool) (z : α → Bool) : Bool :=
  match u with
  | Sum.inr b => b
  | Sum.inl i => eval (B.step i z) z
termination_by B.meas u
decreasing_by exact B.meas_step i z

end OBDD

end ObddLB

end ObddSize

/-! ## Part 3. Refutations and derivations (paper §2, "OBDD(∧) refutations"; §6.1,
"Reordering"; §8 for derivations)

Sources: `ObddLB/Random/Semantic.lean`, `ObddLB/Random/Derivation.lean`. -/

section Semantic

open Filter Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

namespace OBDD

variable {pos : α → ℕ}

/-- The function computed by `B`: evaluation of its root. -/
def fn (B : OBDD α pos) (z : α → Bool) : Prop := B.eval B.root z = true

end OBDD

/-- An OBDD(∧) refutation of `F` in order `pos` (paper §2). Each line is an OBDD in order `pos`.
Its function equals that of a clause of `F`, or the conjunction of the functions of two earlier
lines. The last line computes the constant false. -/
structure ObddRefutation (F : Finset (Clause α)) (pos : α → ℕ) where
  len : ℕ
  line : Fin (len + 1) → OBDD α pos
  step : ∀ j, (∃ C ∈ F, ∀ z, (line j).fn z ↔ C.Sat z) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ ∀ z, (line j).fn z ↔ (line i₁).fn z ∧ (line i₂).fn z)
  last : ∀ z, ¬ (line (Fin.last len)).fn z

/-- An OBDD(∧, r) refutation of `F` (paper §6, Reordering). Line `j` is an OBDD in its own
injective order `ord j`. Its function equals that of a clause of `F`; or the conjunction of the functions of two
earlier lines that share an order (the conclusion's order is free); or the function of an
earlier line (reordering). The last line computes the constant false. -/
structure ObddRRefutation (F : Finset (Clause α)) where
  len : ℕ
  ord : Fin (len + 1) → α → ℕ
  ord_inj : ∀ j, Function.Injective (ord j)
  line : ∀ j, OBDD α (ord j)
  step : ∀ j, (∃ C ∈ F, ∀ z, (line j).fn z ↔ C.Sat z) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ ord i₁ = ord i₂ ∧
      ∀ z, (line j).fn z ↔ (line i₁).fn z ∧ (line i₂).fn z) ∨
    (∃ i, i < j ∧ ∀ z, (line j).fn z ↔ (line i).fn z)
  last : ∀ z, ¬ (line (Fin.last len)).fn z

end ObddLB

end Semantic

section Derivation

open Finset

set_option linter.unusedSectionVars false

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- An OBDD(∧, r) derivation from `F` whose lines are OBDDs, with designated labels: the rules
of `ObddRRefutation`, without the requirement that the last line be false. The label of line
`j` is `{C}` for an axiom `C`, the union of the premises' labels for a conjunction, and the
premise's label for a reordering. -/
structure ObddRDerivation (F : Finset (Clause α)) where
  len : ℕ
  ord : Fin (len + 1) → α → ℕ
  ord_inj : ∀ j, Function.Injective (ord j)
  line : ∀ j, OBDD α (ord j)
  label : Fin (len + 1) → Finset (Clause α)
  step : ∀ j, (∃ C ∈ F, label j = {C} ∧ ∀ z, (line j).fn z ↔ C.Sat z) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ ord i₁ = ord i₂ ∧ label j = label i₁ ∪ label i₂ ∧
      ∀ z, (line j).fn z ↔ (line i₁).fn z ∧ (line i₂).fn z) ∨
    (∃ i, i < j ∧ label j = label i ∧ ∀ z, (line j).fn z ↔ (line i).fn z)

end ObddLB

end Derivation

/-! ## Part 4. The random `k`-CNF model (paper §1, "Our results"; §7)

Sources: `ObddLB/Random/Vendor.lean`, `ObddLB/Random/Formula.lean`, `ObddLB/Random/Signs.lean`.

A formula with `m` clauses on `n` variables is `w : Fin m → Vendor.Clause n k`. `favg` over
all such `w` is the average over `m` independent uniform clauses, drawn with replacement. So
`favg (fun w => if E w then 0 else 1)` is the probability that `E` fails. -/

namespace ObddLB

namespace Vendor

/-- A `k`-clause over `Fin n`: a `k`-element support and a sign for each variable. -/
def Clause (n k : ℕ) :=
  (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)

instance clauseFintype (n k : ℕ) : Fintype (Clause n k) := by
  classical
  unfold Clause
  infer_instance

/-- The uniform average of a real function on a finite type (`0` on an empty type). -/
noncomputable def favg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

end Vendor

end ObddLB

section Formula

open Finset

namespace ObddLB

variable {n k m : ℕ}

/-- The clause of a model clause: one literal per support variable. -/
def toClause (c : Vendor.Clause n k) : Clause (Fin n) :=
  c.1.1.attach.image (fun v => (v.1, c.2 v))

/-- The clause family of an indexed formula: the set of its distinct clauses. -/
def formulaOf (w : Fin m → Vendor.Clause n k) : Finset (Clause (Fin n)) :=
  univ.image fun i => toClause (w i)

end ObddLB

end Formula

section SignsFile

open Finset Filter

namespace ObddLB

section Signs

open Classical

variable {n m k : ℕ}

/-- `w'` and `w` have the same supports. -/
def SameSupp (w' w : Fin m → Vendor.Clause n k) : Prop := ∀ i, (w' i).1 = (w i).1

/-- `E` holds for every signing of the supports of `w`. -/
def AllSigns (E : (Fin m → Vendor.Clause n k) → Prop) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ w' : Fin m → Vendor.Clause n k, SameSupp w' w → E w'

end Signs

end ObddLB

end SignsFile

/-! ## Part 5. The events

Sources: `ObddLB/Random/Semantic.lean`, `ObddLB/Random/LabelFree.lean`.

In each event, `(P.line j).N` is the number of internal nodes of the OBDD of line `j`, and
`2 ^ r ≤ (P.line j).N + 2` with `c * n < r` says that this OBDD, with its two sinks counted,
has at least `2 ^ r > 2 ^ (c n)` nodes. -/

section SemanticEvents

open Filter Finset

namespace ObddLB

/-- Every OBDD(∧) refutation of the formula, in every order, has a line with at least
`2^r - 2` internal nodes, for some `r > c n`. -/
def SemSizeEvent (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ pos : Fin n → ℕ, Function.Injective pos → ∀ P : ObddRefutation (formulaOf w) pos,
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2

/-- Every OBDD(∧, r) refutation of the formula has a line whose OBDD, in that line's own
order, has at least `2^r - 2` internal nodes, for some `r > c n`. -/
def SemSizeEventR (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ P : ObddRRefutation (formulaOf w),
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2

end ObddLB

end SemanticEvents

section LabelFreeFile

open Finset Filter

namespace ObddLB

section LabelFree

open Classical

variable {n m k : ℕ}

/-- In every OBDD(∧, r) derivation from `F`, every line `e` that computes `⋀ F` is preceded
by a line `j < e` with at least `2^r − 2` internal nodes, `r > c n`, that does not compute
`⋀ F` and whose label has hereditary density at most `d`. -/
def LabelFreeCompileEvent (d c : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ (P : ObddRDerivation (formulaOf w)) (e : Fin (P.len + 1)),
    (∀ z, (P.line e).fn z ↔ CNFSat z (formulaOf w)) →
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2 ∧ j < e ∧
      ¬ (∀ z, (P.line j).fn z ↔ CNFSat z (formulaOf w)) ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ d * ((varsOf T).card : ℝ)

end LabelFree

end ObddLB

end LabelFreeFile

/-! ## Part 6. The theorems

Each has the form: there is `c > 0` such that the probability that the event fails tends to
`0` as `n → ∞`, where the formula has `⌊α n⌋` clauses. `README.md` lists every difference in
form between these statements and the ones printed in the paper. -/

section Theorems

open Filter Finset

namespace ObddLB

open Classical in
/-- **Theorem 1.1** (`thm:main`). For `k ≥ 3` and `α > 0`, with probability tending to `1`,
every OBDD(∧) refutation of a random `k`-CNF with `⌊α n⌋` clauses, in every order, has a line
whose OBDD has more than `2^{cn}` nodes, counting the two sinks. -/
theorem random_kcnf_obdd_size_semantic (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SemSizeEvent c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  sorry

open Classical in
/-- **Theorem 1.3 (i)** (`thm:ext`). The same for OBDD(∧, r) refutations, with any number of
orders and reordering; each line's OBDD is in that line's own order. -/
theorem random_kcnf_obddr_size_semantic (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SemSizeEventR c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  sorry

end ObddLB

end Theorems

section TheoremsSigns

open Finset Filter

namespace ObddLB

section Signs

open Classical

variable {n m k : ℕ}

/-- **Theorems 1.1 and 1.3 (i), for every signing.** With probability tending to `1` over the
supports, both conclusions hold for every assignment of signs to the clauses. -/
theorem random_kcnf_obdd_size_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (fun w' => SemSizeEvent c w' ∧ SemSizeEventR c w') w then (0:ℝ) else 1))
      atTop (nhds 0) :=
  sorry

end Signs

section LabelFree

open Classical

variable {n m k : ℕ}

/-- **Theorem 1.4 (i)** (`thm:threshold`), the statement about derivations, for
`α > 1/(k−1)`. There are `d` with `1/(k−1) < d < α` and `c > 0` such that, with probability
tending to `1`, for every signing: in every OBDD(∧, r) derivation from `F`, every line that
computes `⋀ F` is preceded by a line with more than `2^{cn}` nodes, counting the two sinks,
that does not compute `⋀ F` and whose label has hereditary density at most `d`. -/
theorem random_kcnf_labelfree_above_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ d c : ℝ, 1 / ((k : ℝ) - 1) < d ∧ d < α ∧ 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (LabelFreeCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) :=
  sorry

end LabelFree

end ObddLB

end TheoremsSigns
