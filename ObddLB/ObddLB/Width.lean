/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# Cut width and the NAND certificate (paper Lemma 3.1)

`cutWidth f L` counts the distinct subfunctions of `f` obtained by fixing the
variables of the cut `L`. This is the width of a quasi-reduced OBDD for `f` at
that level of any order whose prefix is `L`. The OBDD size is at least
`cutWidth − 2`; that is the standard fact that distinct subfunctions are
computed by distinct nodes, formalized as `OBDD.cutWidth_le` in `Random/ObddSize.lean`.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Combine a prefix assignment `x` (used on `L`) with a suffix assignment `y`. -/
def merge (L : α → Prop) [DecidablePred L] (x y : α → Bool) : α → Bool :=
  fun v => if L v then x v else y v

open Classical in
/-- The distinct subfunctions of `f` after fixing the variables in the cut `L`. -/
noncomputable def subfunctions (f : (α → Bool) → Prop) (L : α → Prop) [DecidablePred L] :
    Finset ((α → Bool) → Prop) :=
  Finset.univ.image (fun x => fun y => f (merge L x y))

/-- Width of `f` at the cut `L`. -/
noncomputable def cutWidth (f : (α → Bool) → Prop) (L : α → Prop) [DecidablePred L] : ℕ :=
  (subfunctions f L).card

open Classical in
/-- The assignment equal to `σ` except at the points `a i`, where it takes the value
making the literal `(a i = sa i)` false iff `e i`. -/
private noncomputable def flipAt {r : ℕ} (a : Fin r → α) (sa : Fin r → Bool) (σ : α → Bool)
    (e : Fin r → Bool) : α → Bool :=
  fun v => if h : ∃ i, a i = v then (if e h.choose then !sa h.choose else sa h.choose) else σ v

omit [Fintype α] in
private lemma flipAt_at {r : ℕ} {a : Fin r → α} (hainj : Function.Injective a)
    (sa : Fin r → Bool) (σ : α → Bool) (e : Fin r → Bool) (i : Fin r) :
    flipAt a sa σ e (a i) = if e i then !sa i else sa i := by
  have h : ∃ j, a j = a i := ⟨i, rfl⟩
  have hc : h.choose = i := hainj h.choose_spec
  unfold flipAt
  rw [dite_eq_left h, hc]

omit [Fintype α] in
private lemma flipAt_off {r : ℕ} {a : Fin r → α} (sa : Fin r → Bool) (σ : α → Bool)
    (e : Fin r → Bool) {v : α} (hv : ∀ i, a i ≠ v) :
    flipAt a sa σ e v = σ v := by
  unfold flipAt
  rw [dite_eq_right]
  rintro ⟨i, hi⟩
  exact hv i hi

/-- **NAND certificate (paper Lemma 3.1).** Suppose that, after fixing every variable outside
the `a`s and `b`s as in `σ`, `f` becomes the conjunction of the `r` independent
2-clauses `(a i = sa i) ∨ (b i = sb i)`, with all `a i ∈ L` and all `b i ∉ L`.
Then `f` has at least `2^r` distinct subfunctions at the cut. -/
theorem nand_width (f : (α → Bool) → Prop) (L : α → Prop) [DecidablePred L] {r : ℕ}
    (a b : Fin r → α) (ha : ∀ i, L (a i)) (hb : ∀ i, ¬ L (b i))
    (hainj : Function.Injective a) (hbinj : Function.Injective b)
    (sa sb : Fin r → Bool) (σ : α → Bool)
    (hf : ∀ z : α → Bool, (∀ v, (∀ i, v ≠ a i ∧ v ≠ b i) → z v = σ v) →
      (f z ↔ ∀ i, z (a i) = sa i ∨ z (b i) = sb i)) :
    2 ^ r ≤ cutWidth f L := by
  classical
  let X := fun e : Fin r → Bool => flipAt a sa σ e
  let Y := fun e : Fin r → Bool => flipAt b sb σ e
  have key : ∀ e e' : Fin r → Bool,
      f (merge L (X e) (Y e')) ↔ ∀ i, ¬ (e i = true ∧ e' i = true) := by
    intro e e'
    rw [hf]
    · apply forall_congr'
      intro i
      simp only [merge, ha i, hb i, ite_true, ite_false, X, Y, flipAt_at hainj,
        flipAt_at hbinj]
      cases e i <;> cases e' i <;> cases sa i <;> cases sb i <;> simp
    · intro v hv
      simp only [merge]
      split_ifs
      · exact flipAt_off sa σ e fun i h => (hv i).1 h.symm
      · exact flipAt_off sb σ e' fun i h => (hv i).2 h.symm
  let g := fun e : Fin r → Bool => fun y => f (merge L (X e) y)
  have h3 : ∀ (i : Fin r) (e : Fin r → Bool),
      (∀ j, ¬ (e j = true ∧ decide (j = i) = true)) ↔ e i = false := by
    intro i e
    constructor
    · intro H
      simpa using H i
    · rintro H j ⟨hj, hji⟩
      simp only [decide_eq_true_eq] at hji
      subst hji
      simp [H] at hj
  have ginj : Function.Injective g := by
    intro e1 e2 h
    funext i
    have h1 := congrFun h (Y fun j => decide (j = i))
    have h2 := (key e1 _).symm.trans ((Iff.of_eq h1).trans (key e2 _))
    rw [h3, h3] at h2
    cases h1' : e1 i <;> cases h2' : e2 i <;> simp_all
  calc 2 ^ r = (univ : Finset (Fin r → Bool)).card := by simp
    _ = (univ.image g).card := (card_image_of_injective _ ginj).symm
    _ ≤ (subfunctions f L).card := by
      apply card_le_card
      intro s hs
      rw [mem_image] at hs
      obtain ⟨e, -, rfl⟩ := hs
      unfold subfunctions
      rw [mem_image]
      exact ⟨X e, mem_univ _, rfl⟩


/-- **Rectangle covers (1-fooling set).** Under the hypotheses of `nand_width`, every cover
of the 1-inputs of `f` by rectangles over the partition `(L, ¬L)` has at least `2^r`
rectangles. A rectangle is a pair of predicates `P j`, `Q j`; since `merge L x y` reads `x`
only on `L` and `y` only off `L`, this is the general (possibly overlapping) rectangle
cover. Disjoint covers, as given by SDDs and structured d-DNNFs, are a special case. -/
theorem nand_rect_cover (f : (α → Bool) → Prop) (L : α → Prop) [DecidablePred L] {r : ℕ}
    (a b : Fin r → α) (ha : ∀ i, L (a i)) (hb : ∀ i, ¬ L (b i))
    (hainj : Function.Injective a) (hbinj : Function.Injective b)
    (sa sb : Fin r → Bool) (σ : α → Bool)
    (hf : ∀ z : α → Bool, (∀ v, (∀ i, v ≠ a i ∧ v ≠ b i) → z v = σ v) →
      (f z ↔ ∀ i, z (a i) = sa i ∨ z (b i) = sb i))
    {ι : Type*} (s : Finset ι) (P Q : ι → (α → Bool) → Prop)
    (hcover : ∀ x y, f (merge L x y) ↔ ∃ j ∈ s, P j x ∧ Q j y) :
    2 ^ r ≤ s.card := by
  classical
  let X := fun e : Fin r → Bool => flipAt a sa σ e
  let Y := fun e : Fin r → Bool => flipAt b sb σ e
  have key : ∀ e e' : Fin r → Bool,
      f (merge L (X e) (Y e')) ↔ ∀ i, ¬ (e i = true ∧ e' i = true) := by
    intro e e'
    rw [hf]
    · apply forall_congr'
      intro i
      simp only [merge, ha i, hb i, ite_true, ite_false, X, Y, flipAt_at hainj,
        flipAt_at hbinj]
      cases e i <;> cases e' i <;> cases sa i <;> cases sb i <;> simp
    · intro v hv
      simp only [merge]
      split_ifs
      · exact flipAt_off sa σ e fun i h => (hv i).1 h.symm
      · exact flipAt_off sb σ e' fun i h => (hv i).2 h.symm
  have hone : ∀ e : Fin r → Bool, ∃ j ∈ s, P j (X e) ∧ Q j (Y fun i => !e i) := by
    intro e
    refine (hcover _ _).mp ((key _ _).mpr fun i => ?_)
    cases e i <;> simp
  choose J hJs hJ using hone
  have hJinj : Function.Injective J := by
    intro e e' h
    have h1 := (key e (fun i => !e' i)).mp ((hcover _ _).mpr ⟨J e, hJs e, (hJ e).1, h ▸ (hJ e').2⟩)
    have h2 := (key e' (fun i => !e i)).mp
      ((hcover _ _).mpr ⟨J e', hJs e', (hJ e').1, h ▸ (hJ e).2⟩)
    funext i
    have := h1 i
    have := h2 i
    cases he : e i <;> cases he' : e' i <;> simp_all
  calc 2 ^ r = (univ : Finset (Fin r → Bool)).card := by simp
    _ = (univ.image J).card := (card_image_of_injective _ hJinj).symm
    _ ≤ s.card := card_le_card fun j hj => by
      obtain ⟨e, -, rfl⟩ := mem_image.mp hj
      exact hJs e

end ObddLB
