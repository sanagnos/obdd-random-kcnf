/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Semantic

/-!
# Building an OBDD from its subfunctions (the converse of Proposition `prop:width`)

`exists_obdd_le`: if `f` has at most `W` subfunctions at every threshold cut of the injective
order `pos`, then some OBDD in order `pos` computes `f` with at most `|α| · W` internal nodes.

The diagram is the quasi-reduced one. Its nodes are the pairs `(v, g)` of a variable `v` and a
subfunction `g` of `f` at the cut just before `v`. The `b`-child of `(v, g)` is
`(v', g[v := b])` for the successor `v'` of `v` in the order, or the sink `g[v := b]` (a
constant) if `v` is last. The value of the node `(v, g)` on `z` is `g z`.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ObddLB

section Build

open Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- `g` with the variable `v` set to `b`. -/
def updFn (g : (α → Bool) → Prop) (v : α) (b : Bool) : (α → Bool) → Prop :=
  fun y => g (Function.update y v b)

lemma updFn_self {g : (α → Bool) → Prop} {v : α} {z : α → Bool} : updFn g v (z v) z ↔ g z := by
  unfold updFn
  rw [Function.update_eq_self]

/-- Setting `v` in a subfunction at the cut before `v` gives a subfunction at the cut before
the successor `v'` of `v`. -/
lemma updFn_mem {f : (α → Bool) → Prop} {pos : α → ℕ} {v v' : α}
    (hs : ∀ u, pos u < pos v' ↔ pos u < pos v ∨ u = v) {g : (α → Bool) → Prop}
    (hg : g ∈ subfunctions f (fun u => pos u < pos v)) (b : Bool) :
    updFn g v b ∈ subfunctions f (fun u => pos u < pos v') := by
  unfold subfunctions at hg ⊢
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hg
  refine Finset.mem_image.mpr ⟨Function.update a v b, Finset.mem_univ _, ?_⟩
  funext y
  unfold updFn
  congr 1
  funext u
  unfold merge
  by_cases huv : u = v
  · rw [huv]
    have h1 : pos v < pos v' := (hs v).mpr (Or.inr rfl)
    simp [h1]
  · have h2 : pos u < pos v' ↔ pos u < pos v := by rw [hs u]; simp [huv]
    by_cases h3 : pos u < pos v
    · simp [h3, h2.mpr h3, Function.update_of_ne huv]
    · simp [h3, mt h2.mp h3, Function.update_of_ne huv]

/-- After the last variable is set, a subfunction at the cut before it is constant. -/
lemma updFn_const {f : (α → Bool) → Prop} {pos : α → ℕ} (hpos : Function.Injective pos) {v : α}
    (hlast : ∀ u, pos u ≤ pos v) {g : (α → Bool) → Prop}
    (hg : g ∈ subfunctions f (fun u => pos u < pos v)) (b : Bool) (y y' : α → Bool) :
    updFn g v b y ↔ updFn g v b y' := by
  unfold subfunctions at hg
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hg
  unfold updFn
  have h : merge (fun u => pos u < pos v) a (Function.update y v b) =
      merge (fun u => pos u < pos v) a (Function.update y' v b) := by
    funext u
    unfold merge
    by_cases huv : u = v
    · rw [huv]; simp
    · have : pos u < pos v := lt_of_le_of_ne (hlast u) fun h => huv (hpos h)
      simp [this]
  change f (merge (fun u => pos u < pos v) a (Function.update y v b)) ↔
    f (merge (fun u => pos u < pos v) a (Function.update y' v b))
  rw [h]

/-- `f` is its own subfunction at the cut before the first variable. -/
lemma self_mem_subfunctions {f : (α → Bool) → Prop} {pos : α → ℕ} {v0 : α}
    (hmin : ∀ u, pos v0 ≤ pos u) : f ∈ subfunctions f (fun u => pos u < pos v0) := by
  unfold subfunctions
  refine Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, ?_⟩
  funext y
  congr 1
  funext u
  unfold merge
  simp [not_lt.mpr (hmin u)]

/-- Every variable has a successor in the order, or is last. -/
lemma exists_succ_or_last (pos : α → ℕ) (hpos : Function.Injective pos) (v : α) :
    (∃ v', pos v < pos v' ∧ ∀ u, pos u < pos v' ↔ pos u < pos v ∨ u = v) ∨
      ∀ u, pos u ≤ pos v := by
  by_cases hne : (univ.filter fun u => pos v < pos u).Nonempty
  · obtain ⟨v', hv', hmin⟩ := exists_min_image _ pos hne
    have hvv' := (mem_filter.mp hv').2
    refine Or.inl ⟨v', hvv', fun u => ⟨fun h => ?_, fun h => ?_⟩⟩
    · by_contra hcon
      push Not at hcon
      have hlt : pos v < pos u := lt_of_le_of_ne hcon.1 fun h' => hcon.2 (hpos h').symm
      have := hmin u (mem_filter.mpr ⟨mem_univ _, hlt⟩)
      omega
    · rcases h with h | h
      · omega
      · rw [h]; exact hvv'
  · refine Or.inr fun u => ?_
    by_contra hcon
    exact hne ⟨u, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩

/-- **An OBDD from a bound on cut widths.** -/
theorem exists_obdd_le (f : (α → Bool) → Prop) (pos : α → ℕ) (hpos : Function.Injective pos)
    (W : ℕ) (hW : ∀ k0 : ℕ, cutWidth f (fun u => pos u < k0) ≤ W) :
    ∃ D : OBDD α pos, D.Computes f ∧ D.N ≤ Fintype.card α * W := by
  let Node := Σ v : α, ↥(subfunctions f (fun u => pos u < pos v))
  let N := Fintype.card Node
  let e : Node ≃ Fin N := Fintype.equivFin Node
  let child : Node → Bool → Fin N ⊕ Bool := fun x b =>
    if h : ∃ v', pos x.1 < pos v' ∧ ∀ u, pos u < pos v' ↔ pos u < pos x.1 ∨ u = x.1 then
      Sum.inl (e ⟨h.choose, ⟨updFn x.2.1 x.1 b, updFn_mem h.choose_spec.2 x.2.2 b⟩⟩)
    else Sum.inr (decide (updFn x.2.1 x.1 b (fun _ => false)))
  let root : Fin N ⊕ Bool :=
    if h : (univ : Finset α).Nonempty then
      Sum.inl (e ⟨(exists_min_image univ pos h).choose, ⟨f, self_mem_subfunctions fun u =>
        (exists_min_image univ pos h).choose_spec.2 u (mem_univ u)⟩⟩)
    else Sum.inr (decide (f fun _ => false))
  let val : Fin N ⊕ Bool → (α → Bool) → Bool := fun u z =>
    Sum.elim (fun i => decide ((e.symm i).2.1 z)) (fun b => b) u
  have hord : ∀ (x : Node) (b : Bool) (j : Fin N), child x b = Sum.inl j →
      pos x.1 < pos (e.symm j).1 := by
    intro x b j hj
    by_cases h : ∃ v', pos x.1 < pos v' ∧ ∀ u, pos u < pos v' ↔ pos u < pos x.1 ∨ u = x.1
    · simp only [child, dif_pos h] at hj
      rw [← Sum.inl.inj hj, Equiv.symm_apply_apply]
      exact h.choose_spec.1
    · simp only [child, dif_neg h] at hj
      exact absurd hj (by simp)
  have hval : ∀ (x : Node) (b : Bool) (z : α → Bool), z x.1 = b →
      val (child x b) z = decide (x.2.1 z) := by
    intro x b z hz
    have hs : updFn x.2.1 x.1 b z ↔ x.2.1 z := by rw [← hz]; exact updFn_self
    by_cases h : ∃ v', pos x.1 < pos v' ∧ ∀ u, pos u < pos v' ↔ pos u < pos x.1 ∨ u = x.1
    · simp only [child, dif_pos h, val, Sum.elim_inl]
      rw [Equiv.symm_apply_apply]
      exact decide_eq_decide.mpr hs
    · simp only [child, dif_neg h, val, Sum.elim_inr]
      have hl := (exists_succ_or_last pos hpos x.1).resolve_left h
      exact decide_eq_decide.mpr
        ((updFn_const hpos hl x.2.2 b (fun _ => false) z).trans hs)
  refine ⟨{ N := N, var := fun i => (e.symm i).1, lo := fun i => child (e.symm i) false,
            hi := fun i => child (e.symm i) true, root := root,
            lo_ord := fun i j h => hord _ _ j h, hi_ord := fun i j h => hord _ _ j h },
    ⟨val, ⟨fun b z => rfl, fun i z => ?_⟩, fun z => ?_⟩, ?_⟩
  · change decide ((e.symm i).2.1 z) = if z (e.symm i).1 = true then
      val (child (e.symm i) true) z else val (child (e.symm i) false) z
    by_cases hz : z (e.symm i).1 = true
    · rw [if_pos hz]; exact (hval _ true z hz).symm
    · rw [if_neg hz]; exact (hval _ false z (by simpa using hz)).symm
  · change f z ↔ val root z = true
    by_cases h : (univ : Finset α).Nonempty
    · simp only [root, dif_pos h, val, Sum.elim_inl, decide_eq_true_eq]
      rw [Equiv.symm_apply_apply]
    · simp only [root, dif_neg h, val, Sum.elim_inr, decide_eq_true_eq]
      have hz : z = fun _ => false := funext fun a => absurd ⟨a, mem_univ a⟩ h
      rw [hz]
  · change Fintype.card Node ≤ Fintype.card α * W
    rw [Fintype.card_sigma]
    calc ∑ v : α, Fintype.card ↥(subfunctions f (fun u => pos u < pos v))
        = ∑ v : α, cutWidth f (fun u => pos u < pos v) := by
          simp [cutWidth, Fintype.card_coe]
      _ ≤ ∑ _v : α, W := sum_le_sum fun v _ => hW (pos v)
      _ = Fintype.card α * W := by simp

end Build

end ObddLB
