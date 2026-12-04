/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Width
import ObddLB.Greedy

/-!
# OBDD size is at least `cutWidth − 2`

An ordered BDD over `α` with respect to an order `pos : α → ℕ`: internal nodes `Fin N`,
each labelled by a variable and with a `lo` and a `hi` child; a child is an internal node
or a sink (`Sum.inr b`). Along every edge between internal nodes `pos` strictly increases.

The semantics is given by the node equations (`OBDD.IsEval`): a sink `b` evaluates to `b`;
an internal node evaluates to its `hi` child if its variable is true, else to its `lo`
child. On an ordered DAG these equations have at most one solution (`OBDD.isEval_unique`).
`B.Computes f` says that the root evaluates to `f`.

`OBDD.cutWidth_le`: if `B` computes `f`, then for every threshold cut
`{v | pos v < k0}`, `cutWidth f cut ≤ N + 2`. Every prefix assignment leads from the root
to a node at or below the cut (or a sink), and the subfunction is the function of that
node, which reads only variables below the cut.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- An ordered binary decision diagram with respect to `pos`. -/
structure OBDD (α : Type*) (pos : α → ℕ) where
  N : ℕ
  var : Fin N → α
  lo : Fin N → Fin N ⊕ Bool
  hi : Fin N → Fin N ⊕ Bool
  root : Fin N ⊕ Bool
  lo_ord : ∀ i j, lo i = Sum.inl j → pos (var i) < pos (var j)
  hi_ord : ∀ i j, hi i = Sum.inl j → pos (var i) < pos (var j)

namespace OBDD

variable {pos : α → ℕ} (B : OBDD α pos)

/-- `val` solves the node equations of `B`. -/
def IsEval (val : Fin B.N ⊕ Bool → (α → Bool) → Bool) : Prop :=
  (∀ b z, val (Sum.inr b) z = b) ∧
    ∀ i z, val (Sum.inl i) z = if z (B.var i) then val (B.hi i) z else val (B.lo i) z

/-- `B` computes `f`. -/
def Computes (f : (α → Bool) → Prop) : Prop :=
  ∃ val, B.IsEval val ∧ ∀ z, f z ↔ val B.root z = true

/-- The child selected by `z` at node `i`. -/
def step (i : Fin B.N) (z : α → Bool) : Fin B.N ⊕ Bool := if z (B.var i) then B.hi i else B.lo i

omit [DecidableEq α] [Fintype α] in
lemma step_ord (i : Fin B.N) (z : α → Bool) (j : Fin B.N) (h : B.step i z = Sum.inl j) :
    pos (B.var i) < pos (B.var j) := by
  unfold step at h
  split_ifs at h
  · exact B.hi_ord i j h
  · exact B.lo_ord i j h

omit [DecidableEq α] [Fintype α] in
lemma IsEval.inl {val} (hv : B.IsEval val) (i : Fin B.N) (z : α → Bool) :
    val (Sum.inl i) z = val (B.step i z) z := by
  rw [hv.2]; unfold step; split_ifs <;> rfl

omit [DecidableEq α] in
lemma pos_lt_Kmax (v : α) : pos v < Kmax pos := by
  have : id (pos v) ≤ (univ.image pos).sup id := le_sup (mem_image_of_mem pos (mem_univ v))
  simp only [Kmax, id] at this ⊢
  omega

/-- The induction measure: distance of a node's position to the top. -/
def meas : Fin B.N ⊕ Bool → ℕ
  | Sum.inl i => Kmax pos - pos (B.var i)
  | Sum.inr _ => 0

omit [DecidableEq α] in
lemma meas_step (i : Fin B.N) (z : α → Bool) : B.meas (B.step i z) < B.meas (Sum.inl i) := by
  have hi := pos_lt_Kmax (pos := pos) (B.var i)
  cases h : B.step i z with
  | inl j =>
    have := B.step_ord i z j h
    have hj := pos_lt_Kmax (pos := pos) (B.var j)
    simp only [meas]
    omega
  | inr b =>
    simp only [meas]
    omega

/-- Induction principle over nodes, following steps. -/
lemma node_induction (P : Fin B.N ⊕ Bool → Prop) (hs : ∀ b, P (Sum.inr b))
    (hi : ∀ i, (∀ z, P (B.step i z)) → P (Sum.inl i)) : ∀ u, P u := by
  intro u
  induction h : B.meas u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    cases u with
    | inr b => exact hs b
    | inl i =>
      apply hi
      intro z
      exact ih _ (h ▸ B.meas_step i z) _ rfl

/-- The node equations have at most one solution. -/
theorem isEval_unique {val val' : Fin B.N ⊕ Bool → (α → Bool) → Bool} (hv : B.IsEval val)
    (hv' : B.IsEval val') : val = val' := by
  funext u z
  refine B.node_induction (fun u => val u z = val' u z) (fun b => by rw [hv.1, hv'.1])
    (fun i ih => ?_) u
  rw [hv.inl, hv'.inl]
  exact ih z

/-- Evaluation of a node by following steps; it terminates because `pos` increases
along every edge. -/
noncomputable def eval [Fintype α] (u : Fin B.N ⊕ Bool) (z : α → Bool) : Bool :=
  match u with
  | Sum.inr b => b
  | Sum.inl i => eval (B.step i z) z
termination_by B.meas u
decreasing_by exact B.meas_step i z

/-- `eval` solves the node equations. -/
theorem eval_isEval : B.IsEval B.eval := by
  refine ⟨fun b z => by rw [eval], fun i z => ?_⟩
  rw [eval]
  unfold step
  split_ifs <;> rfl

/-- The node equations have a solution (with `isEval_unique`: exactly one). -/
theorem exists_isEval : ∃ val, B.IsEval val := ⟨B.eval, B.eval_isEval⟩

/-- Every OBDD computes a function: the one given by evaluating its root. -/
theorem computes_eval : B.Computes (fun z => B.eval B.root z = true) :=
  ⟨B.eval, B.eval_isEval, fun _ => Iff.rfl⟩

/-- A node at or below the cut (or a sink). -/
def Below (k0 : ℕ) : Fin B.N ⊕ Bool → Prop
  | Sum.inl i => k0 ≤ pos (B.var i)
  | Sum.inr _ => True

/-- Nodes below the cut read only variables below the cut. -/
lemma below_reads {val} (hv : B.IsEval val) (k0 : ℕ) :
    ∀ u, B.Below k0 u → ∀ z z' : α → Bool, (∀ v, ¬ pos v < k0 → z v = z' v) →
      val u z = val u z' := by
  refine B.node_induction _ (fun b _ z z' _ => by rw [hv.1, hv.1]) ?_
  intro i ih hb z z' hzz
  have hb' : k0 ≤ pos (B.var i) := hb
  have hvar : z (B.var i) = z' (B.var i) := hzz _ (by omega)
  have hst : B.step i z = B.step i z' := by unfold step; rw [hvar]
  rw [hv.inl, hv.inl, ← hst]
  apply ih z _ z z' hzz
  cases h : B.step i z with
  | inl j =>
    have := B.step_ord i z j h
    change k0 ≤ pos (B.var j)
    omega
  | inr b => trivial

/-- Every prefix assignment leads to a node at or below the cut. -/
lemma reach_below {val} (hv : B.IsEval val) (k0 : ℕ) (x : α → Bool) :
    ∀ u, ∃ u', B.Below k0 u' ∧ ∀ y, val u (merge (fun v => pos v < k0) x y) =
      val u' (merge (fun v => pos v < k0) x y) := by
  refine B.node_induction _ (fun b => ⟨Sum.inr b, trivial, fun y => rfl⟩) ?_
  intro i ih
  by_cases hb : k0 ≤ pos (B.var i)
  · exact ⟨Sum.inl i, hb, fun y => rfl⟩
  · have hL : pos (B.var i) < k0 := by omega
    have hst : ∀ y, B.step i (merge (fun v => pos v < k0) x y) =
        B.step i (merge (fun v => pos v < k0) x (fun _ => false)) := by
      intro y; unfold step merge; simp [hL]
    obtain ⟨u', hu', heq⟩ := ih (merge (fun v => pos v < k0) x (fun _ => false))
    refine ⟨u', hu', fun y => ?_⟩
    rw [hv.inl, hst y]
    exact heq y

/-- **OBDD size.** If `B` computes `f`, then at every threshold cut of its order,
`cutWidth f ≤ (number of internal nodes) + 2`. -/
theorem cutWidth_le {f : (α → Bool) → Prop} (hB : B.Computes f) (k0 : ℕ) :
    cutWidth f (fun v => pos v < k0) ≤ B.N + 2 := by
  classical
  obtain ⟨val, hv, hf⟩ := hB
  have hsub : subfunctions f (fun v => pos v < k0) ⊆
      (univ : Finset (Fin B.N ⊕ Bool)).image (fun u => fun y => val u y = true) := by
    intro g hg
    unfold subfunctions at hg
    obtain ⟨x, -, rfl⟩ := mem_image.mp hg
    obtain ⟨u', hu', heq⟩ := B.reach_below hv k0 x B.root
    refine mem_image.mpr ⟨u', mem_univ _, ?_⟩
    funext y
    rw [hf, heq y, B.below_reads hv k0 u' hu' (merge (fun v => pos v < k0) x y) y]
    intro v hv'
    simp [merge, hv']
  unfold cutWidth
  calc (subfunctions f (fun v => pos v < k0)).card
      ≤ ((univ : Finset (Fin B.N ⊕ Bool)).image (fun u => fun y => val u y = true)).card :=
        card_le_card hsub
    _ ≤ (univ : Finset (Fin B.N ⊕ Bool)).card := card_image_le
    _ = B.N + 2 := by simp

end OBDD

end ObddLB
