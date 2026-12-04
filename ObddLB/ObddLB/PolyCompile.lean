/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Boundary
import ObddLB.Random.Derivation

/-!
# Compiling along an order with small boundaries (paper Theorem `thm:threshold` (ii), deterministic part)

* `exists_derivation_of_boundary`: if every threshold cut of the injective order `pos` has
  boundary of size at most `s` in `F`, then there is an OBDD(∧) derivation in the one order
  `pos` that builds `⋀ F` (clause by clause: axioms and conjunctions only), all of whose OBDDs
  have at most `|α| (1 + 2^s)` internal nodes.
* `primalOf E`: the graph on the vertices in which two distinct vertices are adjacent when
  some edge of the hypergraph `E` contains both. `CompLe E s`: every connected component of
  it has at most `s` vertices.
* `exists_order_of_compLe`: if every component of the support hypergraph of `F` has at most
  `s` vertices, the order that lists the components one after another has all boundaries of
  size at most `s`.
* `poly_compile_of_compLe`: the two combined.
-/

open Finset

set_option linter.unusedSectionVars false

namespace ObddLB

section PolyCompile

open Classical

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Clause-by-clause compilation in one order.** -/
theorem exists_derivation_of_boundary (F : Finset (Clause α)) (hF : F.Nonempty) (pos : α → ℕ)
    (hpos : Function.Injective pos) (s : ℕ)
    (hs : ∀ k0 : ℕ, (boundary F (fun u => pos u < k0)).card ≤ s) :
    ∃ P : ObddRDerivation F, (∀ j, P.ord j = pos) ∧ P.Builds ∧
      (∀ j, (∃ C ∈ F, P.label j = {C}) ∨
        ∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.label j = P.label i₁ ∪ P.label i₂) ∧
      ∀ j, (P.line j).N ≤ Fintype.card α * (1 + 2 ^ s) := by
  set m := F.card with hm
  have hm1 : 1 ≤ m := card_pos.mpr hF
  let e : Fin m ≃ ↥F := F.equivFin.symm
  let Cn : ℕ → Clause α := fun i => if h : i < m then (e ⟨i, h⟩).1 else ∅
  have hCn : ∀ i, i < m → Cn i ∈ F := by
    intro i hi
    simp only [Cn, dif_pos hi]
    exact (e ⟨i, hi⟩).2
  let pre : ℕ → Finset (Clause α) := fun i => (range (i + 1)).image Cn
  have hpre0 : pre 0 = {Cn 0} := by simp [pre]
  have hpreS : ∀ i, pre (i + 1) = pre i ∪ {Cn (i + 1)} := by
    intro i
    simp only [pre]
    rw [range_add_one, image_insert, insert_eq, union_comm]
  have hpreF : ∀ i, i < m → pre i ⊆ F := by
    intro i hi C hC
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
    exact hCn t (by have := mem_range.mp ht; omega)
  have hpreL : pre (m - 1) = F := by
    refine Subset.antisymm (hpreF _ (by omega)) fun C hC => ?_
    refine mem_image.mpr ⟨(e.symm ⟨C, hC⟩).val, mem_range.mpr (by have := (e.symm ⟨C, hC⟩).2; omega), ?_⟩
    simp only [Cn, dif_pos (e.symm ⟨C, hC⟩).2]
    simp
  let lab : ℕ → Finset (Clause α) := fun j =>
    if j % 2 = 0 then pre (j / 2) else {Cn ((j + 1) / 2)}
  have hlabF : ∀ j, j ≤ 2 * (m - 1) → lab j ⊆ F := by
    intro j hj
    by_cases hpar : j % 2 = 0
    · simp only [lab, if_pos hpar]
      exact hpreF _ (by omega)
    · simp only [lab, if_neg hpar]
      exact singleton_subset_iff.mpr (hCn _ (by omega))
  have hex : ∀ j : Fin (2 * (m - 1) + 1), ∃ D : OBDD α pos,
      D.Computes (fun z => CNFSat z (lab j.val)) ∧ D.N ≤ Fintype.card α * (1 + 2 ^ s) :=
    fun j => exists_obdd_boundary F (lab j.val) (hlabF _ (by have := j.2; omega)) pos hpos s hs
  have hfn : ∀ j : Fin (2 * (m - 1) + 1), ∀ z,
      (hex j).choose.fn z ↔ CNFSat z (lab j.val) := fun j z =>
    (((hex j).choose.computes_iff).mp (hex j).choose_spec.1 z).symm
  have hstep : ∀ j : Fin (2 * (m - 1) + 1),
      (∃ C ∈ F, lab j.val = {C}) ∨
        ∃ i₁ i₂ : Fin (2 * (m - 1) + 1), i₁ < j ∧ i₂ < j ∧
          lab j.val = lab i₁.val ∪ lab i₂.val := by
    intro j
    have hj := j.2
    by_cases hpar : j.val % 2 = 0
    · by_cases h0 : j.val = 0
      · refine Or.inl ⟨Cn 0, hCn 0 (by omega), ?_⟩
        simp only [lab, h0]
        simpa using hpre0
      · refine Or.inr ⟨⟨j.val - 2, by omega⟩, ⟨j.val - 1, by omega⟩,
          Fin.lt_def.mpr (by change j.val - 2 < j.val; omega),
          Fin.lt_def.mpr (by change j.val - 1 < j.val; omega), ?_⟩
        have e1 : j.val / 2 = (j.val - 2) / 2 + 1 := by omega
        have e2 : (j.val - 2) % 2 = 0 := by omega
        have e3 : ¬ (j.val - 1) % 2 = 0 := by omega
        have e4 : (j.val - 1 + 1) / 2 = (j.val - 2) / 2 + 1 := by omega
        simp only [lab, if_pos hpar, if_pos e2, if_neg e3, e1, e4]
        exact hpreS _
    · refine Or.inl ⟨Cn ((j.val + 1) / 2), hCn _ (by omega), ?_⟩
      simp only [lab, if_neg hpar]
  refine ⟨{ len := 2 * (m - 1), ord := fun _ => pos, ord_inj := fun _ => hpos,
            line := fun j => (hex j).choose, label := fun j => lab j.val,
            step := fun j => ?_ }, fun _ => rfl, ?_, hstep, fun j => (hex j).choose_spec.2⟩
  · rcases hstep j with ⟨C, hC, hl⟩ | ⟨i₁, i₂, h₁, h₂, hl⟩
    · refine Or.inl ⟨C, hC, hl, fun z => ?_⟩
      rw [hfn j z, hl, cnfSat_singleton]
    · refine Or.inr (Or.inl ⟨i₁, i₂, h₁, h₂, rfl, hl, fun z => ?_⟩)
      rw [hfn j z, hfn i₁ z, hfn i₂ z, hl, cnfSat_union]
  · change lab (2 * (m - 1)) = F
    have e1 : (2 * (m - 1)) % 2 = 0 := by omega
    have e2 : 2 * (m - 1) / 2 = m - 1 := by omega
    simp only [lab, if_pos e1, e2]
    exact hpreL

/-- The primal graph of a hypergraph: distinct vertices in a common edge are adjacent. -/
def primalOf (E : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ ∃ e ∈ E, u ∈ e ∧ v ∈ e
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.2, he.2.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every connected component of the hypergraph `E` has at most `s` vertices. -/
def CompLe (E : Finset (Finset α)) (s : ℝ) : Prop :=
  ∀ c : (primalOf E).ConnectedComponent,
    ((univ.filter fun v => (primalOf E).connectedComponentMk v = c).card : ℝ) ≤ s

/-- **Components one after another.** -/
theorem exists_order_of_compLe (F : Finset (Clause α)) (s : ℕ)
    (h : CompLe (F.image Clause.vars) s) :
    ∃ pos : α → ℕ, Function.Injective pos ∧
      ∀ k0 : ℕ, (boundary F (fun u => pos u < k0)).card ≤ s := by
  set G := primalOf (F.image Clause.vars) with hG
  haveI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let idx : G.ConnectedComponent ≃ Fin (Fintype.card G.ConnectedComponent) :=
    Fintype.equivFin _
  let rk : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  set n := Fintype.card α with hn
  let pos : α → ℕ := fun v => (idx (G.connectedComponentMk v)).val * n + (rk v).val
  have hrk : ∀ v, (rk v).val < n := fun v => (rk v).2
  have hpos : Function.Injective pos := by
    intro u v huv
    simp only [pos] at huv
    have h1 := congrArg (· % n) huv
    simp only [Nat.mul_add_mod_of_lt (hrk u), Nat.mul_add_mod_of_lt (hrk v)] at h1
    exact rk.injective (Fin.ext h1)
  -- two variables of one clause lie in one component
  have hsame : ∀ C ∈ F, ∀ u ∈ C.vars, ∀ v ∈ C.vars,
      G.connectedComponentMk u = G.connectedComponentMk v := by
    intro C hC u hu v hv
    by_cases huv : u = v
    · rw [huv]
    · exact SimpleGraph.ConnectedComponent.sound
        (SimpleGraph.Adj.reachable ⟨huv, C.vars, mem_image_of_mem _ hC, hu, hv⟩)
  refine ⟨pos, hpos, fun k0 => ?_⟩
  rcases (boundary F (fun u => pos u < k0)).eq_empty_or_nonempty with h0 | ⟨u0, hu0⟩
  · rw [h0]; simp
  obtain ⟨hu0L, C0, hC0, hu0C, v0, hv0C, hv0L⟩ := mem_boundary.mp hu0
  have hsub : boundary F (fun u => pos u < k0) ⊆
      univ.filter fun v => G.connectedComponentMk v = G.connectedComponentMk u0 := by
    intro u hu
    obtain ⟨huL, C, hC, huC, v, hvC, hvL⟩ := mem_boundary.mp hu
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hcv := hsame C hC u huC v hvC
    have hcv0 := hsame C0 hC0 u0 hu0C v0 hv0C
    apply idx.injective
    apply Fin.ext
    by_contra hne
    have hv := hrk v
    have hv0 := hrk v0
    simp only [pos, not_lt] at huL hvL hu0L hv0L
    rw [← hcv] at hvL
    rw [← hcv0] at hv0L
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h2 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h2
      omega
    · have h2 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at h2
      omega
  have hc := h (G.connectedComponentMk u0)
  have : (boundary F (fun u => pos u < k0)).card ≤
      (univ.filter fun v => G.connectedComponentMk v = G.connectedComponentMk u0).card :=
    card_le_card hsub
  exact_mod_cast (show ((boundary F (fun u => pos u < k0)).card : ℝ) ≤ s from
    le_trans (by exact_mod_cast this) hc)

/-- **Theorem `thm:threshold` (ii), deterministic part.** If every component of the support
hypergraph of the nonempty family `F` has at most `s` vertices, then some order `pos` and some
OBDD(∧) derivation in that order build `⋀ F` with every OBDD of at most `|α| (1 + 2^s)`
internal nodes. -/
theorem poly_compile_of_compLe (F : Finset (Clause α)) (hF : F.Nonempty) (s : ℕ)
    (h : CompLe (F.image Clause.vars) s) :
    ∃ pos : α → ℕ, Function.Injective pos ∧ ∃ P : ObddRDerivation F,
      (∀ j, P.ord j = pos) ∧ P.Builds ∧
      (∀ j, (∃ C ∈ F, P.label j = {C}) ∨
        ∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.label j = P.label i₁ ∪ P.label i₂) ∧
      ∀ j, (P.line j).N ≤ Fintype.card α * (1 + 2 ^ s) := by
  obtain ⟨pos, hpos, hb⟩ := exists_order_of_compLe F s h
  exact ⟨pos, hpos, exists_derivation_of_boundary F hF pos hpos s hb⟩

end PolyCompile

end ObddLB
