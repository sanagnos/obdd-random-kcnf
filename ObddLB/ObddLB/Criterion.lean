/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Semantic

/-!
# Expansion implies hardness: the deterministic criterion (paper Theorem `thm:structp`)

Paper Theorem `thm:structp` (the explicit form of Theorem `thm:struct`), for OBDD(∧) and
OBDD(∧, r) refutations whose lines are OBDDs. It is `theoremD` / `theoremD_reorder` with
`ρ = (β+1)/(2β)` (the paper's `(1 + 1/β)/2`), followed by `OBDD.cutWidth_le`.

With `γ = (β − 1)/(4β)`, let `F` be a proper `k`-uniform CNF, `k ≥ 1`, `β > k/2`, `β > 1`, and
let `R ≥ 1` with `R ≥ (k(β+1) − 2β)/(β − 1)`, `t ≥ R` and `B ≥ 1` be such that

* (E) every set of at most `t` clauses of `F` spans at least `β` times as many variables;
* (N) all clauses outside a set `Bad` with `|Bad| ≤ γ t` have at most `B` clauses of `F` within
  distance `2R`.

If `θ = γ t / (3B) ≥ 1`, every refutation has a line whose OBDD has `N` internal nodes with
`2^r ≤ N + 2` for an integer `r > θ`.

* `criterion_params`: the arithmetic (the three checks in the paper's proof).
* `criterion_obdd`: one order. `criterion_obddr`: several orders, with reordering.
-/

open Finset

namespace ObddLB

/-- The arithmetic of Theorem `thm:structp`: with `ρ = (β+1)/(2β)`, the side conditions of
`theoremD` hold, and `θ = γ t/(3B)` is at most the `θ` of `theoremD`. -/
theorem criterion_params {k t R B : ℕ} {β bad : ℝ} (hk1 : 1 ≤ k)
    (hβ1 : 1 < β) (hB : 1 ≤ B) (hR : ((k : ℝ) * (β + 1) - 2 * β) / (β - 1) ≤ R) (htR : R ≤ t)
    (hbad : bad ≤ (β - 1) / (4 * β) * t) :
    0 ≤ (β + 1) / (2 * β) ∧ (β + 1) / (2 * β) < 1 ∧
    ((k : ℝ) - β) / (β - 1) ≤ R ∧
    ((k : ℝ) * ((β + 1) / (2 * β)) - 1) / (1 - (β + 1) / (2 * β)) ≤ R ∧
    ((k : ℝ) * ((β + 1) / (2 * β)) - 1) / (1 - (β + 1) / (2 * β)) ≤ t ∧
    1 / β < (β + 1) / (2 * β) ∧
    (β - 1) / (4 * β) * t / (3 * B) ≤ (((β + 1) / (2 * β) - 1 / β) * t - bad) / (3 * B) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hb1 : (0 : ℝ) < β - 1 := by linarith
  have h2β : (0 : ℝ) < 2 * β := by linarith
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have htr : (R : ℝ) ≤ t := by exact_mod_cast htR
  set ρ : ℝ := (β + 1) / (2 * β) with hρ
  set γ : ℝ := (β - 1) / (4 * β) with hγ
  have hρm : ρ * (2 * β) = β + 1 := div_mul_cancel₀ _ h2β.ne'
  have hγm : γ * (4 * β) = β - 1 := div_mul_cancel₀ _ (by linarith : (4 * β) ≠ 0)
  have him : 1 / β * (2 * β) = 2 := by field_simp
  have hρ1 : ρ < 1 := by
    have : ρ * (2 * β) < 1 * (2 * β) := by rw [hρm]; linarith
    exact lt_of_mul_lt_mul_right this h2β.le
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρβ : 1 / β < ρ := by
    have : 1 / β * (2 * β) < ρ * (2 * β) := by rw [hρm, him]; linarith
    exact lt_of_mul_lt_mul_right this h2β.le
  have hR' : (k : ℝ) * (β + 1) - 2 * β ≤ R * (β - 1) := by rwa [div_le_iff₀ hb1] at hR
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R := by
    rw [div_le_iff₀ (by linarith)]
    have e1 : ((k : ℝ) * ρ - 1) * (2 * β) = (k : ℝ) * (β + 1) - 2 * β := by
      linear_combination (k : ℝ) * hρm
    have e2 : (R : ℝ) * (1 - ρ) * (2 * β) = R * (β - 1) := by
      linear_combination (-(R : ℝ)) * hρm
    have : ((k : ℝ) * ρ - 1) * (2 * β) ≤ (R : ℝ) * (1 - ρ) * (2 * β) := by rw [e1, e2]; exact hR'
    exact le_of_mul_le_mul_right this h2β
  have hRβ : ((k : ℝ) - β) / (β - 1) ≤ R := by
    rw [div_le_iff₀ hb1]
    nlinarith
  have hκ : ρ - 1 / β = 2 * γ := by
    have : (ρ - 1 / β) * (2 * β) = 2 * γ * (2 * β) := by
      linear_combination hρm - him - hγm
    exact mul_right_cancel₀ h2β.ne' this
  refine ⟨hρ0, hρ1, hRβ, hRρ, hRρ.trans htr, hρβ, ?_⟩
  rw [div_le_div_iff_of_pos_right (by positivity), hκ]
  linarith

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Theorem `thm:structp`, OBDD(∧).** In every (injective) order, every OBDD(∧) refutation of
`F` has a line whose OBDD has at least `2^r − 2` internal nodes, `r > θ = γ t/(3B)`. -/
theorem criterion_obdd (F : Finset (Clause α)) (k : ℕ) (hk1 : 1 ≤ k)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β : ℝ) (hβk : (k : ℝ) < 2 * β) (hβ1 : 1 < β) (t R B : ℕ) (hB : 1 ≤ B) (hR1 : 1 ≤ R)
    (hR : ((k : ℝ) * (β + 1) - 2 * β) / (β - 1) ≤ R) (htR : R ≤ t)
    (hexp : ∀ T ⊆ F, T.card ≤ t → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (Bad : Finset (Clause α)) (hBad : (Bad.card : ℝ) ≤ (β - 1) / (4 * β) * t)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (hθ : 1 ≤ (β - 1) / (4 * β) * t / (3 * B))
    (pos : α → ℕ) (hpos : Function.Injective pos) (P : ObddRefutation F pos) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), (β - 1) / (4 * β) * t / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ (P.line j).N + 2 := by
  obtain ⟨hρ0, hρ1, hRβ, hRρ, ht0, hρβ, hle⟩ := criterion_params hk1 hβ1 hB hR htR hBad
  obtain ⟨j, k0, r, hr, hw⟩ := theoremD F k hproper hk β ((β + 1) / (2 * β)) t R hβ1 hβk hρ0 hρ1
    hR1 hRβ hRρ ht0 hρβ hexp Bad B hB hball pos hpos (hθ.trans hle) P.toRefutation
  exact ⟨j, r, lt_of_le_of_lt hle hr, hw.trans ((P.line j).cutWidth_le (P.computes_label j) k0)⟩

/-- **Theorem `thm:structp`, OBDD(∧, r).** Every OBDD(∧, r) refutation of `F`, with any number
of orders and reordering, has a line whose OBDD, in its own order, has at least `2^r − 2`
internal nodes, `r > θ = γ t/(3B)`. -/
theorem criterion_obddr (F : Finset (Clause α)) (k : ℕ) (hk1 : 1 ≤ k)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β : ℝ) (hβk : (k : ℝ) < 2 * β) (hβ1 : 1 < β) (t R B : ℕ) (hB : 1 ≤ B) (hR1 : 1 ≤ R)
    (hR : ((k : ℝ) * (β + 1) - 2 * β) / (β - 1) ≤ R) (htR : R ≤ t)
    (hexp : ∀ T ⊆ F, T.card ≤ t → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (Bad : Finset (Clause α)) (hBad : (Bad.card : ℝ) ≤ (β - 1) / (4 * β) * t)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (hθ : 1 ≤ (β - 1) / (4 * β) * t / (3 * B)) (P : ObddRRefutation F) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), (β - 1) / (4 * β) * t / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ (P.line j).N + 2 := by
  obtain ⟨hρ0, hρ1, hRβ, hRρ, ht0, hρβ, hle⟩ := criterion_params hk1 hβ1 hB hR htR hBad
  obtain ⟨j, k0, r, hr, hw⟩ := theoremD_reorder F k hproper hk β ((β + 1) / (2 * β)) t R hβ1 hβk
    hρ0 hρ1 hR1 hRβ hRρ ht0 hρβ hexp Bad B hB hball (hθ.trans hle) P.toRRefutation
  exact ⟨j, r, lt_of_le_of_lt hle hr, hw.trans ((P.line j).cutWidth_le (P.computes_label j) k0)⟩

end ObddLB
