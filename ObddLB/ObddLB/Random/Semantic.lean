/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Final

/-!
# Semantic OBDD(∧) and OBDD(∧, r) refutations induce label refutations

The statements of `Final.lean` quantify over label refutations (`Refutation`, `RRefutation`)
together with OBDDs computing the labels. Here a refutation is what the paper (§2, §6)
defines: a sequence of OBDDs whose steps are equalities of Boolean functions.

* `OBDD.fn B`: the function computed by `B`; `OBDD.computes_iff`: `B.Computes f` iff `f = B.fn`.
* `ObddRefutation F pos`: every line is an OBDD in order `pos` computing a clause of `F` or the
  conjunction of two earlier lines; the last line computes the constant false.
  `SemanticExample.nonempty`: the type is inhabited (a refutation of `{x₀}, {¬x₀}`).
* `ObddRRefutation F`: per-line orders; a conjunction needs its two premises to share an order;
  a reordering line computes the same function as an earlier line.
* `ObddRefutation.toRefutation`, `ObddRRefutation.toRRefutation`: the induced label
  refutations (labels by recursion on the line index: an axiom's clause, the union of the
  premises' labels, a copy for a reordering); every line computes `⋀ label j`
  (`computes_label`). `ObddRefutation.ofLabels` is the converse.
* `random_kcnf_obdd_size_semantic`, `random_kcnf_obddr_size_semantic`: the main theorems for
  semantic refutations and the OBDDs that are their lines.
-/

open Filter Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

namespace OBDD

variable {pos : α → ℕ}

/-- The function computed by `B`: evaluation of its root. -/
def fn (B : OBDD α pos) (z : α → Bool) : Prop := B.eval B.root z = true

/-- `B` computes `f` iff `f` is the function of `B`. -/
theorem computes_iff (B : OBDD α pos) {f : (α → Bool) → Prop} :
    B.Computes f ↔ ∀ z, f z ↔ B.fn z := by
  constructor
  · rintro ⟨val, hv, hf⟩ z
    rw [hf z, B.isEval_unique hv B.eval_isEval]
    rfl
  · intro h
    exact ⟨B.eval, B.eval_isEval, h⟩

end OBDD

omit [DecidableEq α] [Fintype α] in
lemma cnfSat_singleton (z : α → Bool) (C : Clause α) : CNFSat z {C} ↔ C.Sat z := by
  simp [CNFSat]

omit [Fintype α] in
lemma cnfSat_union (z : α → Bool) (S₁ S₂ : Finset (Clause α)) :
    CNFSat z (S₁ ∪ S₂) ↔ CNFSat z S₁ ∧ CNFSat z S₂ := by
  simp only [CNFSat, mem_union, or_imp, forall_and]

/-! ### One order -/

/-- An OBDD(∧) refutation of `F` in order `pos` (paper §2). Each line is an OBDD in order `pos`.
Its function equals that of a clause of `F`, or the conjunction of the functions of two earlier
lines. The last line computes the constant false. -/
structure ObddRefutation (F : Finset (Clause α)) (pos : α → ℕ) where
  len : ℕ
  line : Fin (len + 1) → OBDD α pos
  step : ∀ j, (∃ C ∈ F, ∀ z, (line j).fn z ↔ C.Sat z) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ ∀ z, (line j).fn z ↔ (line i₁).fn z ∧ (line i₂).fn z)
  last : ∀ z, ¬ (line (Fin.last len)).fn z

namespace ObddRefutation

variable {F : Finset (Clause α)} {pos : α → ℕ}

open Classical in
/-- The label of line `j`: the chosen axiom clause, or the union of the labels of the chosen
premises. -/
noncomputable def label (P : ObddRefutation F pos) (j : Fin (P.len + 1)) : Finset (Clause α) :=
  if h : ∃ C ∈ F, ∀ z, (P.line j).fn z ↔ C.Sat z then {h.choose}
  else
    have h' := (P.step j).resolve_left h
    P.label h'.choose ∪ P.label h'.choose_spec.choose
termination_by j.val
decreasing_by
  all_goals first
    | exact h'.choose_spec.choose_spec.1
    | exact h'.choose_spec.choose_spec.2.1

/-- The label steps: an axiom `{C}` with `C ∈ F`, or the union of two earlier labels, and
line `j` computes `⋀ label j`. -/
theorem label_spec (P : ObddRefutation F pos) (j : Fin (P.len + 1)) :
    ((∃ C ∈ F, P.label j = {C}) ∨
      (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.label j = P.label i₁ ∪ P.label i₂)) ∧
    ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j) := by
  classical
  refine WellFoundedLT.induction (motive := fun j => ((∃ C ∈ F, P.label j = {C}) ∨
      (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.label j = P.label i₁ ∪ P.label i₂)) ∧
    ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j)) j ?_
  intro j ih
  by_cases h : ∃ C ∈ F, ∀ z, (P.line j).fn z ↔ C.Sat z
  · have hl : P.label j = {h.choose} := by rw [label, dite_eq_left h]
    refine ⟨Or.inl ⟨h.choose, h.choose_spec.1, hl⟩, fun z => ?_⟩
    rw [hl, cnfSat_singleton]
    exact h.choose_spec.2 z
  · have h' := (P.step j).resolve_left h
    have hl : P.label j = P.label h'.choose ∪ P.label h'.choose_spec.choose := by
      rw [label, dite_eq_right h]
    obtain ⟨h₁, h₂, hf⟩ := h'.choose_spec.choose_spec
    refine ⟨Or.inr ⟨_, _, h₁, h₂, hl⟩, fun z => ?_⟩
    rw [hl, cnfSat_union, hf z, (ih _ h₁).2 z, (ih _ h₂).2 z]

/-- **The induced label refutation**: same length, labels `label`. -/
noncomputable def toRefutation (P : ObddRefutation F pos) : Refutation F where
  len := P.len
  label := P.label
  step := fun j => (P.label_spec j).1
  unsat := fun σ hσ => P.last σ (((P.label_spec _).2 σ).mpr hσ)

/-- Line `j` computes the conjunction of its label. -/
theorem computes_label (P : ObddRefutation F pos) (j : Fin (P.len + 1)) :
    (P.line j).Computes (fun z => CNFSat z (P.toRefutation.label j)) :=
  (P.line j).computes_iff.mpr fun z => ((P.label_spec j).2 z).symm

/-- **Converse.** A label refutation together with OBDDs in order `pos` computing its labels is
a semantic refutation with those OBDDs as lines. -/
def ofLabels (P : Refutation F) (D : Fin (P.len + 1) → OBDD α pos)
    (hD : ∀ j, (D j).Computes (fun z => CNFSat z (P.label j))) : ObddRefutation F pos where
  len := P.len
  line := D
  step := fun j => by
    have hf := fun i => (D i).computes_iff.mp (hD i)
    rcases P.step j with ⟨C, hC, h⟩ | ⟨i₁, i₂, h₁, h₂, h⟩
    · refine Or.inl ⟨C, hC, fun z => ?_⟩
      rw [← hf j z, h, cnfSat_singleton]
    · refine Or.inr ⟨i₁, i₂, h₁, h₂, fun z => ?_⟩
      rw [← hf j z, ← hf i₁ z, ← hf i₂ z, h, cnfSat_union]
  last := fun z h => P.unsat z (((D _).computes_iff.mp (hD _) z).mpr h)

end ObddRefutation

/-! ### Several orders, with reordering -/

/-- An OBDD(∧, r) refutation of `F` (paper §6, Reordering). Line `j` is an OBDD in its own injective order
`ord j`. Its function equals that of a clause of `F`; or the conjunction of the functions of two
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

namespace ObddRRefutation

variable {F : Finset (Clause α)}

open Classical in
/-- The label of line `j`: the chosen axiom clause, the union of the labels of the chosen
premises of a conjunction, or a copy of the chosen premise's label for a reordering. -/
noncomputable def label (P : ObddRRefutation F) (j : Fin (P.len + 1)) : Finset (Clause α) :=
  if h : ∃ C ∈ F, ∀ z, (P.line j).fn z ↔ C.Sat z then {h.choose}
  else if h' : ∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.ord i₁ = P.ord i₂ ∧
      ∀ z, (P.line j).fn z ↔ (P.line i₁).fn z ∧ (P.line i₂).fn z then
    P.label h'.choose ∪ P.label h'.choose_spec.choose
  else
    have h'' := ((P.step j).resolve_left h).resolve_left h'
    P.label h''.choose
termination_by j.val
decreasing_by
  all_goals first
    | exact h'.choose_spec.choose_spec.1
    | exact h'.choose_spec.choose_spec.2.1
    | exact h''.choose_spec.1

/-- The label steps of `RDerivation`, and line `j` computes `⋀ label j`. -/
theorem label_spec (P : ObddRRefutation F) (j : Fin (P.len + 1)) :
    ((∃ C ∈ F, P.label j = {C}) ∨
      (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.ord i₁ = P.ord i₂ ∧ P.label j = P.label i₁ ∪ P.label i₂) ∨
      (∃ i, i < j ∧ P.label j = P.label i)) ∧
    ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j) := by
  classical
  refine WellFoundedLT.induction (motive := fun j => ((∃ C ∈ F, P.label j = {C}) ∨
      (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.ord i₁ = P.ord i₂ ∧ P.label j = P.label i₁ ∪ P.label i₂) ∨
      (∃ i, i < j ∧ P.label j = P.label i)) ∧
    ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j)) j ?_
  intro j ih
  by_cases h : ∃ C ∈ F, ∀ z, (P.line j).fn z ↔ C.Sat z
  · have hl : P.label j = {h.choose} := by rw [label, dite_eq_left h]
    refine ⟨Or.inl ⟨h.choose, h.choose_spec.1, hl⟩, fun z => ?_⟩
    rw [hl, cnfSat_singleton]
    exact h.choose_spec.2 z
  by_cases h' : ∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.ord i₁ = P.ord i₂ ∧
      ∀ z, (P.line j).fn z ↔ (P.line i₁).fn z ∧ (P.line i₂).fn z
  · have hl : P.label j = P.label h'.choose ∪ P.label h'.choose_spec.choose := by
      rw [label, dite_eq_right h, dite_eq_left h']
    obtain ⟨h₁, h₂, ho, hf⟩ := h'.choose_spec.choose_spec
    refine ⟨Or.inr (Or.inl ⟨_, _, h₁, h₂, ho, hl⟩), fun z => ?_⟩
    rw [hl, cnfSat_union, hf z, (ih _ h₁).2 z, (ih _ h₂).2 z]
  · have h'' := ((P.step j).resolve_left h).resolve_left h'
    have hl : P.label j = P.label h''.choose := by rw [label, dite_eq_right h, dite_eq_right h']
    obtain ⟨h₁, hf⟩ := h''.choose_spec
    refine ⟨Or.inr (Or.inr ⟨_, h₁, hl⟩), fun z => ?_⟩
    rw [hl, hf z, (ih _ h₁).2 z]

/-- **The induced label refutation**: same length, same orders, labels `label`. -/
noncomputable def toRRefutation (P : ObddRRefutation F) : RRefutation F where
  len := P.len
  label := P.label
  ord := P.ord
  ord_inj := P.ord_inj
  step := fun j => (P.label_spec j).1
  unsat := fun σ hσ => P.last σ (((P.label_spec _).2 σ).mpr hσ)

/-- Line `j` computes the conjunction of its label. -/
theorem computes_label (P : ObddRRefutation F) (j : Fin (P.len + 1)) :
    (P.line j).Computes (fun z => CNFSat z (P.toRRefutation.label j)) :=
  (P.line j).computes_iff.mpr fun z => ((P.label_spec j).2 z).symm

/-- **Converse.** A label refutation with per-line orders, together with OBDDs in those orders
computing its labels, is a semantic OBDD(∧, r) refutation. -/
def ofLabels (P : RRefutation F) (D : ∀ j : Fin (P.len + 1), OBDD α (P.ord j))
    (hD : ∀ j, (D j).Computes (fun z => CNFSat z (P.label j))) : ObddRRefutation F where
  len := P.len
  ord := P.ord
  ord_inj := P.ord_inj
  line := D
  step := fun j => by
    have hf := fun i => (D i).computes_iff.mp (hD i)
    rcases P.step j with ⟨C, hC, h⟩ | ⟨i₁, i₂, h₁, h₂, ho, h⟩ | ⟨i, hi, h⟩
    · refine Or.inl ⟨C, hC, fun z => ?_⟩
      rw [← hf j z, h, cnfSat_singleton]
    · refine Or.inr (Or.inl ⟨i₁, i₂, h₁, h₂, ho, fun z => ?_⟩)
      rw [← hf j z, ← hf i₁ z, ← hf i₂ z, h, cnfSat_union]
    · refine Or.inr (Or.inr ⟨i, hi, fun z => ?_⟩)
      rw [← hf j z, ← hf i z, h]
  last := fun z h => P.unsat z (((D _).computes_iff.mp (hD _) z).mpr h)

end ObddRRefutation

/-! ### The main theorems for semantic refutations -/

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

theorem SizeEvent.semantic {c : ℝ} {n m k : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : SizeEvent c w) : SemSizeEvent c w :=
  fun pos hpos P => h pos hpos P.toRefutation P.line P.computes_label

theorem SizeEventR.semantic {c : ℝ} {n m k : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : SizeEventR c w) : SemSizeEventR c w :=
  fun P => h P.toRRefutation P.line P.computes_label

open Classical in
/-- **Main theorem, semantic form.** For `k ≥ 3` and `α > 0`, with probability tending to `1`,
every OBDD(∧) refutation of a random `k`-CNF with `⌊α n⌋` clauses, in every order, has a line
whose OBDD has at least `2^{cn} - 2` internal nodes. -/
theorem random_kcnf_obdd_size_semantic (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SemSizeEvent c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  whp_of_hyp k hk α hα (fun c _ w => SemSizeEvent c w) fun _ h => (h.size hk).semantic

open Classical in
/-- **Main theorem for OBDD(∧, r), semantic form.** The same, for refutations with any number
of orders and reordering; each line's OBDD is in that line's own order. -/
theorem random_kcnf_obddr_size_semantic (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SemSizeEventR c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  whp_of_hyp k hk α hα (fun c _ w => SemSizeEventR c w) fun _ h => (h.sizeR hk).semantic

/-! ### Non-vacuity: a semantic refutation of `{x₀}, {¬x₀}` -/

namespace SemanticExample

/-- The OBDD of the literal `x₀ = b` over one variable. -/
def litObdd (b : Bool) : OBDD (Fin 1) (fun v => v.val) where
  N := 1
  var := fun _ => 0
  lo := fun _ => Sum.inr (!b)
  hi := fun _ => Sum.inr b
  root := Sum.inl 0
  lo_ord := fun _ _ h => nomatch h
  hi_ord := fun _ _ h => nomatch h

/-- The OBDD of the constant false: no internal node. -/
def falseObdd : OBDD (Fin 1) (fun v => v.val) where
  N := 0
  var := Fin.elim0
  lo := Fin.elim0
  hi := Fin.elim0
  root := Sum.inr false
  lo_ord := fun i => Fin.elim0 i
  hi_ord := fun i => Fin.elim0 i

lemma litObdd_fn (b : Bool) (z : Fin 1 → Bool) : (litObdd b).fn z ↔ z 0 = b := by
  have hi := (litObdd b).eval_isEval
  change (litObdd b).eval (Sum.inl ⟨0, Nat.one_pos⟩) z = true ↔ _
  rw [hi.2]
  change (if z 0 then (litObdd b).eval (Sum.inr b) z
    else (litObdd b).eval (Sum.inr (!b)) z) = true ↔ _
  rw [hi.1, hi.1]
  cases z 0 <;> cases b <;> simp

lemma falseObdd_fn (z : Fin 1 → Bool) : ¬ falseObdd.fn z := by
  change ¬ falseObdd.eval (Sum.inr false) z = true
  rw [falseObdd.eval_isEval.1]
  simp

/-- `ObddRefutation` is inhabited: the lines `x₀`, `¬x₀`, `x₀ ∧ ¬x₀ = 0` refute
`{x₀}, {¬x₀}` in the order of `Fin 1`. -/
theorem nonempty : Nonempty (ObddRefutation
    ({{(0, true)}, {(0, false)}} : Finset (Clause (Fin 1))) (fun v => v.val)) :=
  ⟨{ len := 2
     line := ![litObdd true, litObdd false, falseObdd]
     step := fun j => by
       fin_cases j
       · exact Or.inl ⟨{(0, true)}, by simp, fun z => by simp [litObdd_fn, Clause.Sat]⟩
       · exact Or.inl ⟨{(0, false)}, by simp, fun z => by simp [litObdd_fn, Clause.Sat]⟩
       · refine Or.inr ⟨0, 1, by decide, by decide, fun z => ?_⟩
         simp only [Fin.reduceFinMk, Matrix.cons_val, litObdd_fn]
         constructor
         · intro h; exact absurd h (falseObdd_fn z)
         · rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
     last := fun z => falseObdd_fn z }⟩

end SemanticExample

end ObddLB
