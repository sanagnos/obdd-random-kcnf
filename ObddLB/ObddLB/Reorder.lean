/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.TheoremD

/-!
# Theorem D for OBDD(∧, r): several orders, with reordering (paper Theorem 6.1)

In OBDD(∧, r) (Buss–Itsykson–Knop–Riazanov–Sokolov, Def. 2.1) every line carries its own
variable order. A line is an axiom, the conjunction of two earlier lines that share its
order, or a *reordering* of an earlier line: the same Boolean function in another order.
Lines are recorded, as in `Refutation`, by the clause families they compute.

* `RDerivation F` / `RRefutation F`: labelled lines with per-line injective orders `ord j`
  (a refutation is a derivation whose last label is unsatisfiable). A conjunction
  only needs its two premises to share an order; its own order is free. (BIKRS's rule,
  where the conclusion keeps the premises' order, is the special case.)
* `RDerivation.stopping_subcrit`: with `μ_j = ν(label j)` measured in line `j`'s own order,
  the first line with `μ_j > θ` has no `ρ`-dense subfamily. A dense part would force
  `ν ≥ 3θ` in *every* order. At a conjunction, measure in the premises' common order,
  where `ν ≤ 2θ`; at a reordering of line `i`, measure in line `i`'s order, where `ν ≤ θ`.
* `theoremD_dense`: for any derivation whose last label has a `ρ`-dense subfamily (e.g. a
  bottom-up compilation of a dense `F`, satisfiable or not), some line is wide in its own
  order.
* `theoremD_reorder`: Theorem D with the conclusion in the stopping line's own order.
* `theoremD_dense_subcrit`, `theoremD_reorder_subcrit`: the same, also exporting that the wide
  (stopping) line is sub-critical, hence its label is not the final label and the line is
  intermediate (`j < last`). `theoremD_dense` and `theoremD_reorder` are their corollaries.
* `Refutation.toR`, `theoremD_of_reorder`: a fixed-order refutation is the special case
  of constant `ord`, so `theoremD_reorder` contains `theoremD`.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- An OBDD(∧, r) derivation from `F`: each line has a clause label and its own injective
order. Conjunction requires the two premises to share an order (the conclusion's order is
unconstrained); reordering copies the label of an earlier line into an arbitrary order. -/
structure RDerivation (F : Finset (Clause α)) where
  len : ℕ
  label : Fin (len + 1) → Finset (Clause α)
  ord : Fin (len + 1) → α → ℕ
  ord_inj : ∀ j, Function.Injective (ord j)
  step : ∀ j, (∃ C ∈ F, label j = {C}) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ ord i₁ = ord i₂ ∧ label j = label i₁ ∪ label i₂) ∨
    (∃ i, i < j ∧ label j = label i)

/-- An OBDD(∧, r) refutation: a derivation whose last line is unsatisfiable. -/
structure RRefutation (F : Finset (Clause α)) extends RDerivation F where
  unsat : ∀ σ, ¬ CNFSat σ (label (Fin.last len))

/-- Every line consists of axioms. -/
theorem RDerivation.label_subset {F : Finset (Clause α)} (P : RDerivation F)
    (j : Fin (P.len + 1)) : P.label j ⊆ F := by
  refine WellFoundedLT.induction (motive := fun j => P.label j ⊆ F) j ?_
  intro j ih
  rcases P.step j with ⟨C, hC, h⟩ | ⟨i₁, i₂, h₁, h₂, -, h⟩ | ⟨i, hi, h⟩
  · rw [h]; exact singleton_subset_iff.mpr hC
  · rw [h]; exact union_subset (ih i₁ h₁) (ih i₂ h₂)
  · rw [h]; exact ih i hi

/-- A fixed-order refutation is an OBDD(∧, r) refutation with constant order. -/
def Refutation.toR {F : Finset (Clause α)} (P : Refutation F) (pos : α → ℕ)
    (hpos : Function.Injective pos) : RRefutation F where
  len := P.len
  label := P.label
  ord := fun _ => pos
  ord_inj := fun _ => hpos
  step := fun j => by
    rcases P.step j with h | ⟨i₁, i₂, h₁, h₂, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨i₁, i₂, h₁, h₂, rfl, h⟩)
  unsat := P.unsat

/-- **Stopping with reordering.** Let `μ S π` be subadditive in `S` for each order `π`,
`≤ 1` on axioms, and let `Dense S` be a property such that a dense label has
`μ ≥ 3θ` in every order. If the last line has `μ > θ ≥ 1`, then some line has
`μ > θ` in its own order and a label that is not dense. -/
theorem RDerivation.stopping_subcrit {F : Finset (Clause α)} (P : RDerivation F)
    (μ : Finset (Clause α) → (α → ℕ) → ℕ)
    (hsub : ∀ S₁ S₂ π, μ (S₁ ∪ S₂) π ≤ μ S₁ π + μ S₂ π)
    (hax : ∀ C π, μ {C} π ≤ 1) (θ : ℝ) (hθ : 1 ≤ θ)
    (Dense : Finset (Clause α) → Prop)
    (hdense : ∀ j, Dense (P.label j) → ∀ π, Function.Injective π →
      3 * θ ≤ μ (P.label j) π)
    (hfin : θ < μ (P.label (Fin.last P.len)) (P.ord (Fin.last P.len))) :
    ∃ j, θ < μ (P.label j) (P.ord j) ∧ ¬ Dense (P.label j) := by
  classical
  obtain ⟨j, hj, hmin⟩ := (univ.filter fun j => θ < μ (P.label j) (P.ord j)).exists_min_image
    id ⟨Fin.last P.len, mem_filter.mpr ⟨mem_univ _, hfin⟩⟩
  have hjθ := (mem_filter.mp hj).2
  refine ⟨j, hjθ, fun hD => ?_⟩
  have below : ∀ i < j, (μ (P.label i) (P.ord i) : ℝ) ≤ θ := by
    intro i hi
    by_contra h
    exact absurd (hmin i (mem_filter.mpr ⟨mem_univ _, not_le.mp h⟩)) (not_le.mpr hi)
  rcases P.step j with ⟨C, -, hC⟩ | ⟨i₁, i₂, h₁, h₂, ho, h⟩ | ⟨i, hi, h⟩
  · rw [hC] at hjθ
    have : (μ {C} (P.ord j) : ℝ) ≤ 1 := by exact_mod_cast hax C _
    linarith
  · -- measure the dense label in the premises' common order
    have h3 := hdense j hD (P.ord i₁) (P.ord_inj i₁)
    rw [h] at h3
    have : (μ (P.label i₁ ∪ P.label i₂) (P.ord i₁) : ℝ) ≤
        μ (P.label i₁) (P.ord i₁) + μ (P.label i₂) (P.ord i₁) := by
      exact_mod_cast hsub _ _ _
    have b2 := below i₂ h₂
    rw [← ho] at b2
    linarith [below i₁ h₁]
  · rw [h] at hD
    have h3 := hdense i hD (P.ord i) (P.ord_inj i)
    linarith [below i hi]

variable [Fintype α]

/-- **Pricing a sub-critical line.** If a line `S ⊆ F` has hereditary density `≤ ρ`, then in
any order `pos` some threshold cut has width `≥ 2^ν(S)`. (Lemma A applied to a maximizing
separated crossing set.) -/
theorem subcrit_price (F S : Finset (Clause α)) (hSF : S ⊆ F) (k : ℕ)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hsub : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    (pos : α → ℕ) :
    ∃ k0, 2 ^ nu S R pos ≤ cutWidth (fun z => CNFSat z S) (fun v => pos v < k0) := by
  classical
  obtain ⟨k0, Q, hQ, hQc⟩ := exists_nu S R pos
  let e := Q.equivFin.symm
  let gad : Fin Q.card → Clause α := fun i => (e i).1
  have hgadQ : ∀ i, gad i ∈ Q := fun i => (e i).2
  have hgadS : ∀ i, gad i ∈ S := fun i => hQ.1 (hgadQ i)
  have hcross : ∀ i, Crosses (fun v => pos v < k0) (gad i) := fun i => hQ.2.1 _ (hgadQ i)
  choose a ha haL using fun i => (hcross i).1
  choose b hb hbL using fun i => (hcross i).2
  have hsep : ∀ i i', i ≠ i' → ∀ p : (graphOf S).Walk ⟨gad i, hgadS i⟩
      ⟨gad i', hgadS i'⟩, 2 * R + 1 ≤ p.length := by
    intro i i' hii p
    have hne : gad i ≠ gad i' := fun h => hii (e.injective (Subtype.ext h))
    by_contra hp
    exact hQ.2.2 _ (hgadQ i) _ (hgadQ i') hne ⟨hgadS i, hgadS i', p, not_le.mp hp⟩
  have hw := lemmaA S k (fun C hC => hproper C (hSF hC)) (fun C hC => hk C (hSF hC))
    β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 (fun T hT => hexp T (hT.trans hSF)) hsub
    (fun v => pos v < k0) gad hgadS a b ha hb haL hbL hsep
  exact ⟨k0, hQc ▸ hw⟩

/-- **Theorem D with a dense final label, with the stopping line exported.** As
`theoremD_dense`, and the wide line `j` is sub-critical: every subfamily `T` of its label has
`|T| ≤ ρ|vars T|`. Hence its label is not the final label (which contains a subfamily of
density `> ρ`), and `j` is an intermediate line, `j < last`. -/
theorem theoremD_dense_subcrit (F : Finset (Clause α)) (k : ℕ)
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
    (P : RDerivation F)
    (hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => P.ord j v < k0) ∧
      (∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ)) ∧
      P.label j ≠ P.label (Fin.last P.len) ∧ j < Fin.last P.len := by
  classical
  set θ : ℝ := ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) with hθdef
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hnum : (ρ - 1 / β) * t0 - Bad.card = 3 * B * θ := by
    rw [hθdef]; field_simp
  have ht01 : 1 ≤ t0 := by
    by_contra h
    have h0 : t0 = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hnum
    have : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
    have : 0 < 3 * (B : ℝ) * θ := mul_pos (mul_pos (by norm_num) hB0) (by linarith)
    linarith
  -- a line with a ρ-dense subfamily has ν ≥ 3θ in every injective order
  let Dense : Finset (Clause α) → Prop :=
    fun S => ∃ T ⊆ S, ρ * ((varsOf T).card : ℝ) < T.card
  have hdense : ∀ j, Dense (P.label j) → ∀ π : α → ℕ, Function.Injective π →
      3 * θ ≤ nu (P.label j) R π := by
    rintro j ⟨T, hT, hd⟩ π hπ
    have h := dense_nu F (P.label j) T Bad (P.label_subset j) hT β ρ t0 R B hβ1 ht01 hρβ
      hexp hball π hπ hd
    rw [hnum] at h
    have : 3 * θ * B ≤ (nu (P.label j) R π : ℝ) * B := by linarith
    exact le_of_mul_le_mul_right this hB0
  have hfin : θ < nu (P.label (Fin.last P.len)) R (P.ord (Fin.last P.len)) := by
    have := hdense (Fin.last P.len) hlast (P.ord (Fin.last P.len)) (P.ord_inj _)
    linarith
  -- the stopping line, measured in its own order, is sub-critical
  obtain ⟨j, hj1, hj2⟩ := P.stopping_subcrit (fun S π => nu S R π)
    (fun S₁ S₂ π => nu_union_le S₁ S₂ R π) (fun C π => nu_singleton_le C R π) θ hθ Dense
    hdense hfin
  have hsub : ∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) := by
    intro T hT
    by_contra h
    exact hj2 ⟨T, hT, not_le.mp h⟩
  obtain ⟨k0, hw⟩ := subcrit_price F (P.label j) (P.label_subset j) k hproper hk β ρ t0 R
    hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 hexp hsub (P.ord j)
  have hne : P.label j ≠ P.label (Fin.last P.len) := by
    intro h
    obtain ⟨W, hW, hWd⟩ := hlast
    have := hsub W (h ▸ hW)
    linarith
  have hlt : j < Fin.last P.len :=
    Fin.lt_last_iff_ne_last.mpr fun h => hne (by rw [h])
  exact ⟨j, k0, nu (P.label j) R (P.ord j), hj1, hw, hsub, hne, hlt⟩

/-- **Theorem D for OBDD(∧, r) derivations with a dense final label.** Same hypotheses as
`theoremD`, but for any OBDD(∧, r) derivation (any number of orders, with reordering) whose
last label contains a subfamily of density `> ρ` — for instance a compilation of `∧F` when
`|F| > ρ|vars F|`. Some line `j` has, at a threshold cut of its *own* order `ord j`, width at
least `2^r` with `r > θ`. Unsatisfiability is not needed. -/
theorem theoremD_dense (F : Finset (Clause α)) (k : ℕ)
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
    (P : RDerivation F)
    (hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => P.ord j v < k0) := by
  obtain ⟨j, k0, r, hr, hw, -⟩ := theoremD_dense_subcrit F k hproper hk β ρ t0 R hβ1 hβk hρ0
    hρ1 hR1 hRβ hRρ ht0 hρβ hexp Bad B hB hball hθ P hlast
  exact ⟨j, k0, r, hr, hw⟩

/-- **Theorem D for OBDD(∧, r), with the stopping line exported.** As `theoremD_reorder`, and
the wide line `j` is sub-critical (every subfamily `T` of its label has `|T| ≤ ρ|vars T|`), so
its label is not the final (unsatisfiable) label and `j < last`. -/
theorem theoremD_reorder_subcrit (F : Finset (Clause α)) (k : ℕ)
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
    (P : RRefutation F) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => P.ord j v < k0) ∧
      (∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ)) ∧
      P.label j ≠ P.label (Fin.last P.len) ∧ j < Fin.last P.len := by
  classical
  -- the last line contains a Hall violator, which is dense since ρ < 1
  have hviol : ∃ W ⊆ P.label (Fin.last P.len), (varsOf W).card < W.card := by
    by_contra hno
    push Not at hno
    obtain ⟨σ, hσ⟩ := hall_sat (P.label (Fin.last P.len)) id fun W hW => hno W hW
    exact P.unsat σ hσ
  obtain ⟨W, hW, hWc⟩ := hviol
  have hWc' : ((varsOf W).card : ℝ) < W.card := by exact_mod_cast hWc
  have hρW : ρ * ((varsOf W).card : ℝ) ≤ (varsOf W).card := by
    have : (0 : ℝ) ≤ (varsOf W).card := Nat.cast_nonneg _
    nlinarith
  exact theoremD_dense_subcrit F k hproper hk β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 hρβ hexp
    Bad B hB hball hθ P.toRDerivation ⟨W, hW, by linarith⟩

/-- **Theorem D for OBDD(∧, r).** Same hypotheses as `theoremD`, but the refutation may
use any number of orders, with reordering. Some line `j` has, at a threshold cut of its
*own* order `ord j`, width at least `2^r` with `r > θ`. -/
theorem theoremD_reorder (F : Finset (Clause α)) (k : ℕ)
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
    (P : RRefutation F) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => P.ord j v < k0) := by
  obtain ⟨j, k0, r, hr, hw, -⟩ := theoremD_reorder_subcrit F k hproper hk β ρ t0 R hβ1 hβk hρ0
    hρ1 hR1 hRβ hRρ ht0 hρβ hexp Bad B hB hball hθ P
  exact ⟨j, k0, r, hr, hw⟩

/-- Consistency check: `theoremD_reorder` contains the fixed-order `theoremD`. -/
theorem theoremD_of_reorder (F : Finset (Clause α)) (k : ℕ)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hρβ : 1 / β < ρ)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (Bad : Finset (Clause α)) (B : ℕ) (hB : 1 ≤ B)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (pos : α → ℕ) (hpos : Function.Injective pos)
    (hθ : 1 ≤ ((ρ - 1 / β) * t0 - Bad.card) / (3 * B))
    (P : Refutation F) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => pos v < k0) :=
  theoremD_reorder F k hproper hk β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 hρβ hexp Bad B hB
    hball hθ (P.toR pos hpos)

end ObddLB
