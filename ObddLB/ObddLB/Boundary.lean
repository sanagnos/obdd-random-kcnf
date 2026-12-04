/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.ObddBuild

/-!
# Cut width through the boundary of a cut (paper Proposition `prop:rate` (a))

`boundary F L`: the variables of the cut `L` that share a clause of `F` with a variable
outside `L`.

* `cutWidth_le_boundary`: for every `S ⊆ F`, the conjunction `⋀ S` has at most
  `1 + 2^{|boundary F L|}` subfunctions at `L`. (A clause of `S` inside `L` evaluates to a
  constant; every other clause depends on the assignment to `L` only through the boundary.)
* `exists_obdd_boundary`: if every threshold cut of the order `pos` has boundary of size at
  most `s`, then every `S ⊆ F` has an OBDD in order `pos` with at most `|α| (1 + 2^s)` internal
  nodes. With the two sinks this is the paper's `2 + n (1 + 2^w)`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ObddLB

section Boundary

open Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- The variables of the cut `L` that share a clause of `F` with a variable outside `L`. -/
noncomputable def boundary (F : Finset (Clause α)) (L : α → Prop) : Finset α :=
  univ.filter fun u => L u ∧ ∃ C ∈ F, u ∈ C.vars ∧ ∃ v ∈ C.vars, ¬ L v

lemma mem_boundary {F : Finset (Clause α)} {L : α → Prop} {u : α} :
    u ∈ boundary F L ↔ L u ∧ ∃ C ∈ F, u ∈ C.vars ∧ ∃ v ∈ C.vars, ¬ L v := by
  unfold boundary
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- **Proposition `prop:rate` (a), counting step.** -/
theorem cutWidth_le_boundary (F S : Finset (Clause α)) (hSF : S ⊆ F) (L : α → Prop)
    [DecidablePred L] :
    cutWidth (fun z => CNFSat z S) L ≤ 1 + 2 ^ (boundary F L).card := by
  let φ : (α → Bool) → ((α → Bool) → Prop) := fun a y => CNFSat (merge L a y) S
  let flag : (α → Bool) → Prop := fun a => ∀ C ∈ S, (∀ v ∈ C.vars, L v) → C.Sat a
  have hvar : ∀ {C : Clause α} {l : Lit α}, l ∈ C → l.1 ∈ C.vars := fun hl =>
    mem_image_of_mem _ hl
  have h1 : ∀ a, ¬ flag a → φ a = fun _ => False := by
    intro a ha
    simp only [flag] at ha
    push Not at ha
    obtain ⟨C, hC, hin, hns⟩ := ha
    funext y
    refine propext ⟨fun h => hns ?_, False.elim⟩
    obtain ⟨l, hl, hlv⟩ := h C hC
    refine ⟨l, hl, ?_⟩
    have hL : L l.1 := hin l.1 (hvar hl)
    simpa [merge, hL] using hlv
  have key : ∀ a a', flag a' → (∀ u ∈ boundary F L, a u = a' u) → ∀ y,
      CNFSat (merge L a y) S → CNFSat (merge L a' y) S := by
    intro a a' hf' hb y h C hC
    by_cases hin : ∀ v ∈ C.vars, L v
    · obtain ⟨l, hl, hlv⟩ := hf' C hC hin
      refine ⟨l, hl, ?_⟩
      have hL : L l.1 := hin l.1 (hvar hl)
      simpa [merge, hL] using hlv
    · push Not at hin
      obtain ⟨v, hv, hvL⟩ := hin
      obtain ⟨l, hl, hlv⟩ := h C hC
      refine ⟨l, hl, ?_⟩
      by_cases hL : L l.1
      · have hmem : l.1 ∈ boundary F L :=
          mem_boundary.mpr ⟨hL, C, hSF hC, hvar hl, v, hv, hvL⟩
        have hab := hb l.1 hmem
        simp only [merge, hL, if_true] at hlv ⊢
        rw [← hab]
        exact hlv
      · simpa [merge, hL] using hlv
  have h2 : ∀ a a', flag a → flag a' → (∀ u ∈ boundary F L, a u = a' u) → φ a = φ a' := by
    intro a a' hf hf' hb
    funext y
    exact propext ⟨key a a' hf' hb y, key a' a hf (fun u hu => (hb u hu).symm) y⟩
  let r : (α → Bool) → (↥(boundary F L) → Bool) := fun a u => a u.1
  let ψ : (↥(boundary F L) → Bool) → ((α → Bool) → Prop) := fun b =>
    if h : ∃ a, flag a ∧ r a = b then φ h.choose else fun _ => False
  have hsub : subfunctions (fun z => CNFSat z S) L ⊆
      insert (fun _ => False) (univ.image ψ) := by
    intro g hg
    unfold subfunctions at hg
    obtain ⟨a, -, rfl⟩ := mem_image.mp hg
    by_cases ha : flag a
    · refine mem_insert_of_mem (mem_image.mpr ⟨r a, mem_univ _, ?_⟩)
      have hex : ∃ a', flag a' ∧ r a' = r a := ⟨a, ha, rfl⟩
      simp only [ψ, dif_pos hex]
      exact h2 _ _ hex.choose_spec.1 ha fun u hu => congrFun hex.choose_spec.2 ⟨u, hu⟩
    · exact mem_insert.mpr (Or.inl (h1 a ha))
  have hcard : (univ.image ψ).card ≤ 2 ^ (boundary F L).card := by
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  calc cutWidth (fun z => CNFSat z S) L
      ≤ (insert (fun _ => False) (univ.image ψ)).card := card_le_card hsub
    _ ≤ (univ.image ψ).card + 1 := card_insert_le _ _
    _ ≤ 1 + 2 ^ (boundary F L).card := by omega

/-- **Proposition `prop:rate` (a).** -/
theorem exists_obdd_boundary (F S : Finset (Clause α)) (hSF : S ⊆ F) (pos : α → ℕ)
    (hpos : Function.Injective pos) (s : ℕ)
    (hs : ∀ k0 : ℕ, (boundary F (fun u => pos u < k0)).card ≤ s) :
    ∃ D : OBDD α pos, D.Computes (fun z => CNFSat z S) ∧
      D.N ≤ Fintype.card α * (1 + 2 ^ s) := by
  refine exists_obdd_le _ pos hpos _ fun k0 => ?_
  refine (cutWidth_le_boundary F S hSF _).trans ?_
  have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hs k0)
  omega

end Boundary

end ObddLB
