/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Semantic

/-!
# OBDD(∧, r) derivations whose lines are OBDDs (paper Corollary `cor:compile`, first part)

A *derivation* is built by the rules of an OBDD(∧, r) refutation, without the requirement that
the last line be `0` (paper §`sec:ext`). Whether a derivation "builds `⋀F`" depends on which
clauses are its designated axioms, not only on the functions of its lines, so here every line
carries its designated label as data:

* `ObddRDerivation F`: line `j` is an OBDD in its own injective order `ord j`, with a label
  `label j`. Either the label is `{C}` for a clause `C ∈ F` and the line computes `C`; or it is
  the union of the labels of two earlier lines that share an order, and the line computes the
  conjunction of their functions; or it is the label of an earlier line, and the line computes
  the same function (reordering).
* `ObddRDerivation.toRDerivation`, `computes_label`: the label sequence is an `RDerivation`, and
  every line computes the conjunction of its label.
* `ObddRDerivation.Builds`: the last label is `F`, i.e. every clause of `F` is a designated
  axiom in the ancestry of the last line.
* `ObddRDerivation.wide_of_dense`: **Corollary `cor:compile`, first part, for derivations
  whose lines are OBDDs.** Under the hypotheses of `theoremD`, if the last label contains a
  subfamily of density `> ρ`, some line `j` strictly before the last has an OBDD with at least
  `2^r − 2` internal nodes, `r > θ`; its label has hereditary density `≤ ρ` and differs from
  the last label.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- An OBDD(∧, r) derivation from `F` whose lines are OBDDs, with designated labels. -/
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

namespace ObddRDerivation

variable {F : Finset (Clause α)}

/-- The label sequence is an `RDerivation`. -/
def toRDerivation (P : ObddRDerivation F) : RDerivation F where
  len := P.len
  label := P.label
  ord := P.ord
  ord_inj := P.ord_inj
  step := fun j => by
    rcases P.step j with ⟨C, hC, h, -⟩ | ⟨i₁, i₂, h₁, h₂, ho, h, -⟩ | ⟨i, hi, h, -⟩
    · exact Or.inl ⟨C, hC, h⟩
    · exact Or.inr (Or.inl ⟨i₁, i₂, h₁, h₂, ho, h⟩)
    · exact Or.inr (Or.inr ⟨i, hi, h⟩)

/-- Every line's function is the conjunction of its label. -/
theorem fn_label (P : ObddRDerivation F) (j : Fin (P.len + 1)) :
    ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j) := by
  refine WellFoundedLT.induction
    (motive := fun j => ∀ z, (P.line j).fn z ↔ CNFSat z (P.label j)) j ?_
  intro j ih z
  rcases P.step j with ⟨C, -, h, hf⟩ | ⟨i₁, i₂, h₁, h₂, -, h, hf⟩ | ⟨i, hi, h, hf⟩
  · rw [h, cnfSat_singleton]; exact hf z
  · rw [h, cnfSat_union, hf z, ih _ h₁ z, ih _ h₂ z]
  · rw [h, hf z, ih _ hi z]

/-- Line `j` computes the conjunction of its label. -/
theorem computes_label (P : ObddRDerivation F) (j : Fin (P.len + 1)) :
    (P.line j).Computes (fun z => CNFSat z (P.label j)) :=
  (P.line j).computes_iff.mpr fun z => (P.fn_label j z).symm

/-- The derivation builds `⋀F`: its last label is `F`. -/
def Builds (P : ObddRDerivation F) : Prop := P.label (Fin.last P.len) = F

/-- **Corollary `cor:compile`, first part, for derivations whose lines are OBDDs.** -/
theorem wide_of_dense (P : ObddRDerivation F) (k : ℕ)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hρβ : 1 / β < ρ)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (Bad : Finset (Clause α)) (B : ℕ) (hB : 1 ≤ B)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (hθ : 1 ≤ ((ρ - 1 / β) * t0 - Bad.card) / (3 * B))
    (hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ (P.line j).N + 2 ∧
      (∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ)) ∧
      P.label j ≠ P.label (Fin.last P.len) ∧ j < Fin.last P.len := by
  obtain ⟨j, k0, r, hr, hw, hsub, hne, hlt⟩ := theoremD_dense_subcrit F k hproper hk β ρ t0 R
    hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 hρβ hexp Bad B hB hball hθ P.toRDerivation hlast
  exact ⟨j, r, hr, hw.trans ((P.line j).cutWidth_le (P.computes_label j) k0), hsub, hne, hlt⟩

end ObddRDerivation

end ObddLB
