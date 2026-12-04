/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# Gadget geometry from the separation hypothesis

If distinct gadgets are at walk-distance `≥ 2R+1 ≥ 3` in the clause graph of
`S`, then gadgets are injective and pairwise variable-disjoint, and no clause of
`S` meets two distinct gadgets.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

lemma graphOf_adj {S : Finset (Clause α)} {C D : Clause α} (hC : C ∈ S) (hD : D ∈ S)
    (hne : C ≠ D) {v : α} (hvC : v ∈ C.vars) (hvD : v ∈ D.vars) :
    (graphOf S).Adj ⟨C, hC⟩ ⟨D, hD⟩ := by
  rw [SimpleGraph.induce_adj]
  exact ⟨hne, ⟨v, Finset.mem_inter.mpr ⟨hvC, hvD⟩⟩⟩

variable {S : Finset (Clause α)} {r R : ℕ} {gad : Fin r → Clause α} {hgadS : ∀ i, gad i ∈ S}

/-- Separation hypothesis, as used throughout. -/
def Separated (S : Finset (Clause α)) (R : ℕ) (gad : Fin r → Clause α)
    (hgadS : ∀ i, gad i ∈ S) : Prop :=
  ∀ i j, i ≠ j → ∀ p : (graphOf S).Walk ⟨gad i, hgadS i⟩ ⟨gad j, hgadS j⟩, 2 * R + 1 ≤ p.length

lemma Separated.injective (hsep : Separated S R gad hgadS) : Function.Injective gad := by
  intro i j hij
  by_contra hne
  have h := hsep i j hne ((SimpleGraph.Walk.nil).copy rfl (Subtype.ext hij))
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_nil] at h
  omega

lemma Separated.vars_disjoint (hsep : Separated S R gad hgadS) (hR : 1 ≤ R) {i j : Fin r}
    (hij : i ≠ j) {v : α} (hvi : v ∈ (gad i).vars) (hvj : v ∈ (gad j).vars) : False := by
  have hne : gad i ≠ gad j := fun h => hij (hsep.injective h)
  have hadj := graphOf_adj (hgadS i) (hgadS j) hne hvi hvj
  have h := hsep i j hij hadj.toWalk
  simp at h
  omega

/-- No clause of `S` meets two distinct gadgets. -/
lemma Separated.no_two (hsep : Separated S R gad hgadS) (hR : 1 ≤ R) {i j : Fin r}
    (hij : i ≠ j) {D : Clause α} (hD : D ∈ S) {v w : α} (hvD : v ∈ D.vars)
    (hvi : v ∈ (gad i).vars) (hwD : w ∈ D.vars) (hwj : w ∈ (gad j).vars) : False := by
  by_cases hDi : D = gad i
  · subst hDi; exact hsep.vars_disjoint hR hij hwD hwj
  by_cases hDj : D = gad j
  · subst hDj; exact hsep.vars_disjoint hR hij hvi hvD
  have h1 := graphOf_adj (hgadS i) hD (Ne.symm hDi) hvi hvD
  have h2 := graphOf_adj hD (hgadS j) hDj hwD hwj
  have h := hsep i j hij (SimpleGraph.Walk.cons h1 h2.toWalk)
  simp at h
  omega

end ObddLB
