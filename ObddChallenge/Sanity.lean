/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import Challenge

/-!
# Sanity lemmas for the definitions of `Challenge.lean`

Nothing here is used by the theorems. These lemmas show that the definitions of
`Challenge.lean` mean what their names say, on examples small enough to check by eye. This
file imports only `Challenge`, so it does not depend on the proofs in `ObddLB`.

* `eval_sink`, `eval_node`: `OBDD.eval` satisfies the node equations of a decision diagram.
* `andObdd`: an OBDD for `x₀ ∧ x₁` with two internal nodes. `andObdd_fn` says what it
  computes, `andObdd_fn_cnf` that this is `⋀ {{x₀}, {x₁}}`, and `andObdd_size` that its size
  is `2`, that is, `4` nodes with the two sinks.
* `paddedFalse`: the size counts internal nodes that the root does not reach.
* `refutation`, `rRefutation`: explicit OBDD(∧) and OBDD(∧, r) refutations of the
  unsatisfiable CNF `{{x₀}, {¬x₀}}`, with three lines. `derivation`: an OBDD(∧, r) derivation
  from the satisfiable CNF `{{x₀}, {x₁}}` whose last line computes the CNF, with labels.
* `clause_card`: the random model draws each clause from `2^k · C(n,k)` possibilities.
* `favg_indicator`: `favg` of the indicator of a set is its cardinality divided by the size
  of the space, so `favg (fun w => if E w then 0 else 1)` is the probability that `E` fails.
-/

open Finset

namespace ObddLB

namespace Sanity

/-! ### Evaluation -/

section Eval

variable {α : Type*} [Fintype α] {pos : α → ℕ} (B : OBDD α pos)

/-- A sink evaluates to its own value. -/
theorem eval_sink (b : Bool) (z : α → Bool) : B.eval (Sum.inr b) z = b := by
  rw [OBDD.eval]

/-- A node evaluates to its `hi` child if its variable is true and to its `lo` child if not. -/
theorem eval_node (i : Fin B.N) (z : α → Bool) :
    B.eval (Sum.inl i) z = if z (B.var i) then B.eval (B.hi i) z else B.eval (B.lo i) z := by
  rw [OBDD.eval]
  unfold OBDD.step
  split_ifs <;> rfl

end Eval

/-! ### An OBDD and its size: `x₀ ∧ x₁` -/

/-- The OBDD for `x₀ ∧ x₁` in the order `x₀ < x₁`. Node `0` tests `x₀` and goes to the sink
`false` or to node `1`; node `1` tests `x₁` and goes to the sink `false` or `true`. -/
def andObdd : OBDD (Fin 2) (fun v => v.val) where
  N := 2
  var := ![0, 1]
  lo := ![Sum.inr false, Sum.inr false]
  hi := ![Sum.inl 1, Sum.inr true]
  root := Sum.inl 0
  lo_ord := by decide
  hi_ord := by decide

/-- `andObdd` computes `x₀ ∧ x₁`. -/
theorem andObdd_fn (z : Fin 2 → Bool) : andObdd.fn z ↔ z 0 = true ∧ z 1 = true := by
  have h0 := eval_node andObdd ⟨0, Nat.zero_lt_two⟩ z
  have h1 := eval_node andObdd ⟨1, Nat.one_lt_two⟩ z
  change _ = (if z 0 then andObdd.eval (Sum.inl ⟨1, Nat.one_lt_two⟩) z
    else andObdd.eval (Sum.inr false) z) at h0
  change _ = (if z 1 then andObdd.eval (Sum.inr true) z
    else andObdd.eval (Sum.inr false) z) at h1
  unfold OBDD.fn
  change andObdd.eval (Sum.inl ⟨0, Nat.zero_lt_two⟩) z = true ↔ _
  rw [h0, h1, eval_sink, eval_sink]
  cases z 0 <;> cases z 1 <;> simp

/-- `andObdd` computes the conjunction of the CNF `{{x₀}, {x₁}}`. -/
theorem andObdd_fn_cnf (z : Fin 2 → Bool) :
    andObdd.fn z ↔ CNFSat z ({{(0, true)}, {(1, true)}} : Finset (Clause (Fin 2))) := by
  rw [andObdd_fn]
  simp [CNFSat, Clause.Sat]

/-- The size of `andObdd` is `2`: it has two internal nodes. -/
theorem andObdd_size : andObdd.N = 2 := rfl

/-- With the two sinks, `andObdd` has `4` nodes. This is the count `N + 2` of the theorems. -/
theorem andObdd_size_with_sinks : andObdd.N + 2 = 4 := rfl

/-- An OBDD for the constant false with one internal node that the root does not reach. -/
def paddedFalse : OBDD (Fin 1) (fun v => v.val) where
  N := 1
  var := fun _ => 0
  lo := fun _ => Sum.inr true
  hi := fun _ => Sum.inr true
  root := Sum.inr false
  lo_ord := fun _ _ h => nomatch h
  hi_ord := fun _ _ h => nomatch h

/-- `paddedFalse` computes the constant false, and its unreachable node is counted. -/
theorem paddedFalse_spec : (∀ z, ¬ paddedFalse.fn z) ∧ paddedFalse.N = 1 := by
  refine ⟨fun z => ?_, rfl⟩
  unfold OBDD.fn
  change ¬ paddedFalse.eval (Sum.inr false) z = true
  rw [eval_sink]
  simp

/-! ### Refutations of `{{x₀}, {¬x₀}}` -/

/-- The OBDD of the literal `x₀ = b` over one variable. -/
def litObdd (b : Bool) : OBDD (Fin 1) (fun v => v.val) where
  N := 1
  var := fun _ => 0
  lo := fun _ => Sum.inr (!b)
  hi := fun _ => Sum.inr b
  root := Sum.inl 0
  lo_ord := fun _ _ h => nomatch h
  hi_ord := fun _ _ h => nomatch h

/-- The OBDD of the constant false: no internal node. -/
def falseObdd : OBDD (Fin 1) (fun v => v.val) where
  N := 0
  var := Fin.elim0
  lo := Fin.elim0
  hi := Fin.elim0
  root := Sum.inr false
  lo_ord := fun i => Fin.elim0 i
  hi_ord := fun i => Fin.elim0 i

theorem litObdd_fn (b : Bool) (z : Fin 1 → Bool) : (litObdd b).fn z ↔ z 0 = b := by
  unfold OBDD.fn
  change (litObdd b).eval (Sum.inl ⟨0, Nat.one_pos⟩) z = true ↔ _
  rw [eval_node]
  change (if z 0 then (litObdd b).eval (Sum.inr b) z
    else (litObdd b).eval (Sum.inr (!b)) z) = true ↔ _
  rw [eval_sink, eval_sink]
  cases z 0 <;> cases b <;> simp

theorem falseObdd_fn (z : Fin 1 → Bool) : ¬ falseObdd.fn z := by
  unfold OBDD.fn
  change ¬ falseObdd.eval (Sum.inr false) z = true
  rw [eval_sink]
  simp

/-- The unsatisfiable CNF `{{x₀}, {¬x₀}}`. -/
def contra : Finset (Clause (Fin 1)) := {{(0, true)}, {(0, false)}}

/-- `contra` is unsatisfiable. -/
theorem contra_unsat (z : Fin 1 → Bool) : ¬ CNFSat z contra := by
  simp [contra, CNFSat, Clause.Sat]

/-- **An explicit OBDD(∧) refutation.** The lines `x₀`, `¬x₀`, `x₀ ∧ ¬x₀ = 0` refute
`{{x₀}, {¬x₀}}` in the order of `Fin 1`. -/
def refutation : ObddRefutation contra (fun v => v.val) where
  len := 2
  line := ![litObdd true, litObdd false, falseObdd]
  step := fun j => by
    fin_cases j
    · exact Or.inl ⟨{(0, true)}, by simp [contra], fun z => by simp [litObdd_fn, Clause.Sat]⟩
    · exact Or.inl ⟨{(0, false)}, by simp [contra], fun z => by simp [litObdd_fn, Clause.Sat]⟩
    · refine Or.inr ⟨0, 1, by decide, by decide, fun z => ?_⟩
      simp only [Fin.reduceFinMk, Matrix.cons_val, litObdd_fn]
      constructor
      · intro h; exact absurd h (falseObdd_fn z)
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  last := fun z => falseObdd_fn z

/-- The refutation has three lines, with `1`, `1` and `0` internal nodes. -/
theorem refutation_sizes : refutation.len + 1 = 3 ∧ (refutation.line 0).N = 1 ∧
    (refutation.line 1).N = 1 ∧ (refutation.line 2).N = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **An explicit OBDD(∧, r) refutation**: the same three lines, each in the same order. -/
def rRefutation : ObddRRefutation contra where
  len := 2
  ord := fun _ v => v.val
  ord_inj := fun _ => Fin.val_injective
  line := ![litObdd true, litObdd false, falseObdd]
  step := fun j => by
    fin_cases j
    · exact Or.inl ⟨{(0, true)}, by simp [contra], fun z => by simp [litObdd_fn, Clause.Sat]⟩
    · exact Or.inl ⟨{(0, false)}, by simp [contra], fun z => by simp [litObdd_fn, Clause.Sat]⟩
    · refine Or.inr (Or.inl ⟨0, 1, by decide, by decide, rfl, fun z => ?_⟩)
      simp only [Fin.reduceFinMk, Matrix.cons_val, litObdd_fn]
      constructor
      · intro h; exact absurd h (falseObdd_fn z)
      · rintro ⟨h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)
  last := fun z => falseObdd_fn z

/-! ### A derivation that computes `⋀ F` -/

/-- The OBDD of the literal `x_v` over two variables. -/
def varObdd (v : Fin 2) : OBDD (Fin 2) (fun v => v.val) where
  N := 1
  var := fun _ => v
  lo := fun _ => Sum.inr false
  hi := fun _ => Sum.inr true
  root := Sum.inl 0
  lo_ord := fun _ _ h => nomatch h
  hi_ord := fun _ _ h => nomatch h

theorem varObdd_fn (v : Fin 2) (z : Fin 2 → Bool) : (varObdd v).fn z ↔ z v = true := by
  unfold OBDD.fn
  change (varObdd v).eval (Sum.inl ⟨0, Nat.one_pos⟩) z = true ↔ _
  rw [eval_node]
  change (if z v then (varObdd v).eval (Sum.inr true) z
    else (varObdd v).eval (Sum.inr false) z) = true ↔ _
  rw [eval_sink, eval_sink]
  cases z v <;> simp

/-- The satisfiable CNF `{{x₀}, {x₁}}`. -/
def both : Finset (Clause (Fin 2)) := {{(0, true)}, {(1, true)}}

/-- **An explicit OBDD(∧, r) derivation** from `{{x₀}, {x₁}}`: the lines `x₀`, `x₁`,
`x₀ ∧ x₁`, with labels `{{x₀}}`, `{{x₁}}`, `{{x₀}, {x₁}}`. -/
def derivation : ObddRDerivation both where
  len := 2
  ord := fun _ v => v.val
  ord_inj := fun _ => Fin.val_injective
  line := ![varObdd 0, varObdd 1, andObdd]
  label := ![{{(0, true)}}, {{(1, true)}}, both]
  step := fun j => by
    fin_cases j
    · exact Or.inl ⟨{(0, true)}, by simp [both], rfl,
        fun z => by simp [varObdd_fn, Clause.Sat]⟩
    · exact Or.inl ⟨{(1, true)}, by simp [both], rfl,
        fun z => by simp [varObdd_fn, Clause.Sat]⟩
    · refine Or.inr (Or.inl ⟨0, 1, by decide, by decide, rfl, by decide, fun z => ?_⟩)
      simp only [Fin.reduceFinMk, Matrix.cons_val, varObdd_fn]
      exact andObdd_fn z

/-- The last line of `derivation` computes `⋀ F`, and its label is `F`. -/
theorem derivation_last : (∀ z, (derivation.line (Fin.last 2)).fn z ↔ CNFSat z both) ∧
    derivation.label (Fin.last 2) = both :=
  ⟨andObdd_fn_cnf, rfl⟩

/-! ### The random model -/

/-- There are `C(n,k)` supports. -/
theorem support_card (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard k)
    (by intro s; simp)]
  simp

/-- There are `C(n,k) · 2^k` clauses: a `k`-subset of the variables and a sign for each. -/
theorem clause_card (n k : ℕ) : Fintype.card (Vendor.Clause n k) = n.choose k * 2 ^ k := by
  classical
  change Fintype.card ((s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  trans ∑ _ : {s : Finset (Fin n) // s.card = k}, 2 ^ k
  · apply Finset.sum_congr rfl
    intro s _
    rw [s.property]
  · rw [Finset.sum_const, Finset.card_univ, support_card, smul_eq_mul]

open Classical in
/-- `favg` of the indicator of the failure of `E` is the fraction of points where `E` fails:
the probability of failure under the uniform distribution. -/
theorem favg_indicator {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    Vendor.favg (fun w => if E w then (0:ℝ) else 1) =
      ((univ.filter fun w => ¬ E w).card : ℝ) / Fintype.card Ω := by
  unfold Vendor.favg
  congr 1
  rw [Finset.card_filter]
  push_cast
  exact Finset.sum_congr rfl fun w _ => by split_ifs <;> simp_all

end Sanity

end ObddLB
