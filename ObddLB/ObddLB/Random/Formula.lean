/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Vendor
import ObddLB.Random.Balls

/-!
# From the random model to clause families

* `toClause c`: the clause (set of literals) of a model clause `c : Vendor.Clause n k`.
* `formulaOf w`: the clause family of `w : Fin m → Vendor.Clause n k` (repeated clauses
  collapse).
* `degW w v`: the number of indices `i` with `v` in the support of `w i`; it bounds the
  degree of `v` in `formulaOf w`.
* `formulaOf_expansion`: expansion of the indexed family implies expansion of
  `formulaOf w`.
-/

open Finset

namespace ObddLB

variable {n k m : ℕ}

/-- The clause of a model clause: one literal per support variable. -/
def toClause (c : Vendor.Clause n k) : Clause (Fin n) :=
  c.1.1.attach.image (fun v => (v.1, c.2 v))

lemma toClause_vars (c : Vendor.Clause n k) : (toClause c).vars = c.1.1 := by
  ext x
  simp [toClause, Clause.vars]

lemma toClause_proper (c : Vendor.Clause n k) : (toClause c).Proper := by
  intro l hl l' hl' h
  simp only [toClause, mem_image, mem_attach, true_and] at hl hl'
  obtain ⟨a, rfl⟩ := hl
  obtain ⟨b, rfl⟩ := hl'
  have : a = b := Subtype.ext h
  rw [this]

/-- The clause family of an indexed formula. -/
def formulaOf (w : Fin m → Vendor.Clause n k) : Finset (Clause (Fin n)) :=
  univ.image fun i => toClause (w i)

lemma mem_formulaOf {w : Fin m → Vendor.Clause n k} {C : Clause (Fin n)} :
    C ∈ formulaOf w ↔ ∃ i, toClause (w i) = C := by
  simp [formulaOf]

lemma formulaOf_proper (w : Fin m → Vendor.Clause n k) : ∀ C ∈ formulaOf w, C.Proper := by
  intro C hC
  obtain ⟨i, rfl⟩ := mem_formulaOf.mp hC
  exact toClause_proper _

lemma formulaOf_vars_card (w : Fin m → Vendor.Clause n k) :
    ∀ C ∈ formulaOf w, C.vars.card = k := by
  intro C hC
  obtain ⟨i, rfl⟩ := mem_formulaOf.mp hC
  rw [toClause_vars]
  exact (w i).1.2

/-- The number of clause indices whose support contains `v`. -/
def degW (w : Fin m → Vendor.Clause n k) (v : Fin n) : ℕ :=
  (univ.filter fun i => v ∈ (w i).1.1).card

lemma formulaOf_deg_le (w : Fin m → Vendor.Clause n k) (v : Fin n) :
    ((formulaOf w).filter fun C => v ∈ C.vars).card ≤ degW w v := by
  unfold degW
  refine (card_le_card ?_).trans (card_image_le (f := fun i => toClause (w i)))
  intro C hC
  obtain ⟨hCF, hv⟩ := mem_filter.mp hC
  obtain ⟨i, rfl⟩ := mem_formulaOf.mp hCF
  rw [toClause_vars] at hv
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩

/-- Total degree of the heavy variables (degree `> d0`). -/
def heavyInc (w : Fin m → Vendor.Clause n k) (d0 : ℕ) : ℕ :=
  ∑ v ∈ univ.filter (fun v => d0 < degW w v), degW w v

/-- Expansion of the indexed family, for index sets of size `≤ t0`. -/
def IdxExp (β : ℝ) (t0 : ℕ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ I : Finset (Fin m), I.card ≤ t0 → β * I.card ≤ ((I.biUnion fun i => (w i).1.1).card : ℝ)

/-- Expansion transfers from the indexed family to its clause family. -/
theorem formulaOf_expansion {β : ℝ} {t0 : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : IdxExp β t0 w) :
    ∀ T ⊆ formulaOf w, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ) := by
  intro T hT hc
  have hex : ∀ C ∈ T, ∃ i, toClause (w i) = C := fun C hC => mem_formulaOf.mp (hT hC)
  choose g hg using hex
  set I := T.attach.image (fun C => g C.1 C.2)
  have hinj : Function.Injective (fun C : T => g C.1 C.2) := by
    intro C D hCD
    apply Subtype.ext
    rw [← hg C.1 C.2, ← hg D.1 D.2]
    exact congrArg (fun i => toClause (w i)) hCD
  have hcard : I.card = T.card := by
    rw [card_image_of_injective _ hinj, card_attach]
  have hvars : (I.biUnion fun i => (w i).1.1) = varsOf T := by
    ext x
    simp only [I, varsOf, mem_biUnion, mem_image, mem_attach, true_and]
    constructor
    · rintro ⟨i, ⟨C, rfl⟩, hx⟩
      refine ⟨C.1, C.2, ?_⟩
      rw [← hg C.1 C.2, toClause_vars]
      exact hx
    · rintro ⟨C, hC, hx⟩
      refine ⟨g C hC, ⟨⟨C, hC⟩, rfl⟩, ?_⟩
      rw [← hg C hC, toClause_vars] at hx
      exact hx
  have := h I (hcard ▸ hc)
  rw [hcard, hvars] at this
  exact this

end ObddLB
