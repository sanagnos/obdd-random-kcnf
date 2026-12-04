/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Main

/-!
# The dense-part event

`DenseEvent ρ F`: `F` has a subfamily of density `> ρ`. On the expansion event the clauses of
`F` are distinct (`formulaOf_card_of_idxExp`), so `F` itself is a dense part whenever
`ρ n < ⌊α n⌋` (`denseEvent_formulaOf`); `denseEvent_whp` gives `DenseEvent ρ F` w.h.p. for
every `ρ < α`. This is the random input of the second part of paper Corollary `cor:compile`.
-/

open Finset Filter

namespace ObddLB

/-- `F` has a subfamily of density `> ρ`. -/
def DenseEvent {α : Type*} [DecidableEq α] (ρ : ℝ) (F : Finset (Clause α)) : Prop :=
  ∃ W ⊆ F, ρ * ((varsOf W).card : ℝ) < W.card

/-! ### The dense-part event -/

section Dense

variable {n k m : ℕ}

/-- On the expansion event (at `t0 ≥ 2`, `k < 2β`) the `m` clauses are distinct. -/
lemma formulaOf_card_of_idxExp {β : ℝ} {t0 : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : IdxExp β t0 w) (ht0 : 2 ≤ t0) (hβk : (k : ℝ) < 2 * β) :
    (formulaOf w).card = m := by
  classical
  rw [formulaOf, card_image_of_injective _ ?_, card_univ, Fintype.card_fin]
  intro i j hij
  simp only at hij
  by_contra hne
  have hI := h {i, j} (by rw [card_pair hne]; exact ht0)
  have hv : (w i).1.1 = (w j).1.1 := by rw [← toClause_vars, ← toClause_vars, hij]
  have hU : ({i, j} : Finset (Fin m)).biUnion (fun l => (w l).1.1) = (w i).1.1 := by
    rw [biUnion_insert, singleton_biUnion, hv, union_self]
  rw [hU, (w i).1.2, card_pair hne] at hI
  push_cast at hI
  linarith

/-- `F` itself is a dense part when it has more than `ρ n` distinct clauses. -/
lemma denseEvent_formulaOf {ρ : ℝ} (hρ : 0 ≤ ρ) {w : Fin m → Vendor.Clause n k}
    (hcard : (formulaOf w).card = m) (hm : ρ * n < m) : DenseEvent ρ (formulaOf w) := by
  refine ⟨formulaOf w, subset_refl _, ?_⟩
  have hv : ((varsOf (formulaOf w)).card : ℝ) ≤ n := by
    have := card_le_univ (varsOf (formulaOf w))
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  rw [hcard]
  nlinarith

end Dense

open Classical in
/-- **The dense-part event holds w.h.p. below the clause density.** For `k ≥ 3` and
`0 ≤ ρ < α`, with probability tending to `1` the random `k`-CNF has a subfamily (itself) of
density `> ρ`. -/
theorem denseEvent_whp (k : ℕ) (hk : 3 ≤ k) (α ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρα : ρ < α) :
    Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if DenseEvent ρ (formulaOf w) then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hα : 0 < α := by linarith
  obtain ⟨p1, p2, -, -, -, -, -, -⟩ := fixed_params hk
  set β := betaK k with hβdef
  have hβ1 : 1 ≤ β := p1.le
  have hβk : β + 5 / 4 ≤ k := by rw [hβdef, betaK]; linarith
  have hδ0 : 0 < expDelta α β k := by
    have hA1 : 1 ≤ expA α β k := one_le_expA hα.le hβ1 k
    rw [expDelta]
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4))
      (by linarith))
  set δ := expDelta α β k
  set A := expA α β k
  have hg : Tendsto (fun n : ℕ => 32 * A ^ 4 * β / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply squeeze_zero' (Eventually.of_forall fun n =>
    Vendor.favg_nonneg fun w => by split_ifs <;> norm_num) _ hg
  refine eventually_atTop.mpr ⟨⌈2 / δ⌉₊ + ⌈1 / (α - ρ)⌉₊ + k + 1, fun n hn => ?_⟩
  have hnr : ((⌈2 / δ⌉₊ + ⌈1 / (α - ρ)⌉₊ + k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  push_cast at hnr
  have c1 := Nat.le_ceil (2 / δ)
  have c2 := Nat.le_ceil (1 / (α - ρ))
  have z1 : (0 : ℝ) ≤ ⌈2 / δ⌉₊ := Nat.cast_nonneg _
  have z2 : (0 : ℝ) ≤ ⌈1 / (α - ρ)⌉₊ := Nat.cast_nonneg _
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hn0 : 0 < n := by omega
  have hδn : 2 ≤ δ * n := by
    have : 2 / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ0] at this; linarith
  have hαρ : 1 ≤ (α - ρ) * n := by
    have : 1 / (α - ρ) ≤ n := by linarith
    rw [div_le_iff₀ (by linarith)] at this; linarith
  set m := ⌊α * n⌋₊ with hmdef
  have hm : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hm' : ρ * n < m := by
    have := Nat.lt_floor_add_one (α * n)
    rw [← hmdef] at this
    linarith
  set t0 := ⌊δ * n⌋₊
  have ht0le : (t0 : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have ht02 : 2 ≤ t0 := Nat.le_floor (by exact_mod_cast hδn)
  calc Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        if DenseEvent ρ (formulaOf w) then (0:ℝ) else 1)
      ≤ Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
          if ExpFail β t0 w then (1:ℝ) else 0) := by
        apply Vendor.favg_mono
        intro w
        by_cases h1 : ExpFail β t0 w
        · rw [ite_eq_left h1]; split_ifs <;> norm_num
        · have hc := formulaOf_card_of_idxExp (idxExp_of_not_expFail h1) ht02 p2
          rw [ite_eq_left (denseEvent_formulaOf hρ0 hc hm'), ite_eq_right h1]
    _ ≤ 32 * A ^ 4 * β / n := expFail_prob_le hα.le hβ1 hβk hkn hn0 hm t0 ht0le

end ObddLB
