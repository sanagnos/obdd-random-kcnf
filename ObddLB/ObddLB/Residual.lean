/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.GadgetGeom

/-!
# The residual family `R(S)` of Lemma A

Index type: `Sum.inl D` is a non-gadget clause `D ∈ S`, which keeps every literal
not on an `a`/`b` variable. `Sum.inr (i, l)` is a unit falsifying the literal `l`
of gadget `i`, where `l` is not on `a i` or `b i`.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- Index type of the residual family. -/
abbrev RIdx (α : Type*) (r : ℕ) := Clause α ⊕ (Fin r × Lit α)

section Defs
variable {r : ℕ} (gad : Fin r → Clause α) (a b : Fin r → α)

/-- All `a`/`b` variables. -/
def abSet : Finset α := univ.image a ∪ univ.image b

/-- The valid indices of `R(S)`. -/
def RU (S : Finset (Clause α)) : Finset (RIdx α r) :=
  (S \ univ.image gad).image Sum.inl ∪
  univ.biUnion (fun i => ((gad i).filter (fun l => l.1 ≠ a i ∧ l.1 ≠ b i)).image
    (fun l => (Sum.inr (i, l) : RIdx α r)))

/-- The clause of `R(S)` at an index. -/
def rcl : RIdx α r → Clause α
  | Sum.inl D => D.filter (fun l => l.1 ∉ abSet a b)
  | Sum.inr (_, l) => {(l.1, !l.2)}

/-- The original clause of `S` an index comes from. -/
def orig : RIdx α r → Clause α
  | Sum.inl D => D
  | Sum.inr (i, _) => gad i

/-- The gadgets an index touches. -/
def touch : RIdx α r → Finset (Fin r)
  | Sum.inl D => univ.filter (fun i => a i ∈ D.vars ∨ b i ∈ D.vars)
  | Sum.inr (i, _) => {i}

end Defs

variable {S : Finset (Clause α)} {r : ℕ} {gad : Fin r → Clause α} {a b : Fin r → α}

lemma mem_RU_inl {D : Clause α} :
    (Sum.inl D : RIdx α r) ∈ RU gad a b S ↔ D ∈ S ∧ D ∉ univ.image gad := by
  simp [RU]

lemma mem_RU_inr {i : Fin r} {l : Lit α} :
    (Sum.inr (i, l) : RIdx α r) ∈ RU gad a b S ↔ l ∈ gad i ∧ l.1 ≠ a i ∧ l.1 ≠ b i := by
  simp [RU]

lemma mem_vars {C : Clause α} {v : α} : v ∈ C.vars ↔ ∃ l ∈ C, l.1 = v := by
  simp [Clause.vars]

lemma rcl_vars_sub (_hgadS : ∀ i, gad i ∈ S) {x : RIdx α r} (hx : x ∈ RU gad a b S) :
    (rcl a b x).vars ⊆ (orig gad x).vars := by
  intro v hv
  rcases x with D | ⟨i, l⟩
  · simp only [rcl, orig, mem_vars, mem_filter] at hv ⊢
    obtain ⟨l, ⟨hl, _⟩, rfl⟩ := hv
    exact ⟨l, hl, rfl⟩
  · rw [mem_RU_inr] at hx
    simp only [rcl, orig, mem_vars, mem_singleton] at hv ⊢
    obtain ⟨l', rfl, rfl⟩ := hv
    exact ⟨l, hx.1, rfl⟩

lemma orig_mem (hgadS : ∀ i, gad i ∈ S) {x : RIdx α r} (hx : x ∈ RU gad a b S) :
    orig gad x ∈ S := by
  rcases x with D | ⟨i, l⟩
  · exact (mem_RU_inl.mp hx).1
  · exact hgadS i

lemma orig_vars_sub (ha : ∀ i, a i ∈ (gad i).vars) (hb : ∀ i, b i ∈ (gad i).vars)
    {x : RIdx α r} :
    (orig gad x).vars ⊆ (rcl a b x).vars ∪ (touch a b x).biUnion (fun i => (gad i).vars) := by
  intro v hv
  rcases x with D | ⟨i, l⟩
  · simp only [orig] at hv
    by_cases hab : v ∈ abSet a b
    · apply mem_union_right
      simp only [abSet, mem_union, mem_image, mem_univ, true_and] at hab
      rw [mem_biUnion]
      rcases hab with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact ⟨i, by simp [touch, hv], ha i⟩
      · exact ⟨i, by simp [touch, hv], hb i⟩
    · apply mem_union_left
      obtain ⟨l, hl, rfl⟩ := mem_vars.mp hv
      exact mem_vars.mpr ⟨l, mem_filter.mpr ⟨hl, hab⟩, rfl⟩
  · apply mem_union_right
    simp only [touch, singleton_biUnion]
    exact hv

/-- A non-gadget clause touching gadget `i` shares a variable with it. -/
lemma touch_share (ha : ∀ i, a i ∈ (gad i).vars) (hb : ∀ i, b i ∈ (gad i).vars)
    {D : Clause α} {i : Fin r} (hi : i ∈ touch a b (Sum.inl D : RIdx α r)) :
    ∃ v, v ∈ D.vars ∧ v ∈ (gad i).vars := by
  simp only [touch, mem_filter, mem_univ, true_and] at hi
  rcases hi with h | h
  · exact ⟨a i, h, ha i⟩
  · exact ⟨b i, h, hb i⟩

lemma rcl_inr_vars {i : Fin r} {l : Lit α} :
    (rcl a b (Sum.inr (i, l) : RIdx α r)).vars = {l.1} := by
  simp [rcl, Clause.vars]

end ObddLB
