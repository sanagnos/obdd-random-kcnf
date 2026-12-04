/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# Hall's condition implies satisfiability

If every subfamily of clauses has at least as many variables as clauses, Hall's
theorem gives each clause a private variable. Setting that variable to satisfy
the clause's literal on it satisfies the whole family.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

theorem hall_sat {ι : Type*} [DecidableEq ι] (U : Finset ι) (cl : ι → Clause α)
    (hHall : ∀ W ⊆ U, W.card ≤ (W.biUnion fun x => (cl x).vars).card) :
    ∃ σ : α → Bool, ∀ x ∈ U, (cl x).Sat σ := by
  classical
  let t : U → Finset α := fun x => (cl x.1).vars
  have hH : ∀ s : Finset U, s.card ≤ (s.biUnion t).card := by
    intro s
    have hsub : s.map (Function.Embedding.subtype _) ⊆ U := by
      intro y hy
      rw [mem_map] at hy
      obtain ⟨x, -, rfl⟩ := hy
      exact x.2
    have h := hHall _ hsub
    rw [card_map] at h
    convert h using 2
    ext v
    simp [mem_biUnion, t]
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  have hlit : ∀ x : U, ∃ l ∈ cl x.1, l.1 = f x := by
    intro x
    have := hf x
    simp only [t, Clause.vars, mem_image] at this
    exact this
  let lit : U → Lit α := fun x => (hlit x).choose
  have lit_mem : ∀ x, lit x ∈ cl x.1 := fun x => (hlit x).choose_spec.1
  have lit_var : ∀ x, (lit x).1 = f x := fun x => (hlit x).choose_spec.2
  let σ : α → Bool := fun v => if h : ∃ x : U, f x = v then (lit h.choose).2 else false
  refine ⟨σ, fun x hx => ?_⟩
  let x' : U := ⟨x, hx⟩
  refine ⟨lit x', lit_mem x', ?_⟩
  have h : ∃ y : U, f y = (lit x').1 := ⟨x', (lit_var x').symm⟩
  have hc : h.choose = x' := hfinj (h.choose_spec.trans (lit_var x'))
  simp only [σ, dite_eq_left h, hc]

end ObddLB
