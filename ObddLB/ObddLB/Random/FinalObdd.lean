/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.PropFinal
import ObddLB.Random.Compile

/-!
# The final OBDD of a random `k`-CNF (paper Theorem `thm:final`, OBDD part)

`FinalObddEvent c w`: `⋀ F` is satisfiable, and in every injective order some cut has width
`≥ 2^r`, `r > c n`; so every OBDD for `⋀ F` in that order has `≥ 2^r − 2` internal nodes, and
every rectangle cover of the satisfying assignments over that cut has `≥ 2^r` rectangles.

* `GenEvent.final`: **deterministic assembly** (paper Proposition `prop:final` (i) on the
  random events). On `GenEvent β t0 B R ((d − 1/β)δ/4)`, if `F` has hereditary density
  `≤ ρ < 1` and a subfamily of density `> d > 1/β`, then `FinalObddEvent ((d − 1/β)δ/(3B))`.
* **`random_kcnf_final_obdd`**: for `k ≥ 3` and `α > 0`, **if** with probability tending to `1`
  the formula has hereditary density `≤ ρ` for a constant `ρ < 1`, and a subfamily of density
  `> d` for a constant `d > 1/(k − 5/4)`, then there is `c > 0` with `FinalObddEvent c` with
  probability tending to `1`.

The two hypotheses are the paper's two imports, stated in the model of this development:
sub-criticality below the orientability threshold (paper Lemma `lem:fps`, from
Fountoulakis–Panagiotou–Steger) and the dense part of the giant component (paper Lemma
`lem:giant` (a), from Behrisch–Coja-Oghlan–Kang). The expansion rate is the fixed
`β = k − 5/4`, so the dense part must have density above `1/(k − 5/4)`.
-/

open Finset Filter

namespace ObddLB

/-- Satisfiable, and in every order a cut of width `≥ 2^r`, `r > c n`, with the OBDD and
rectangle-cover consequences. -/
def FinalObddEvent (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  (∃ z : Fin n → Bool, CNFSat z (formulaOf w)) ∧
  ∀ pos : Fin n → ℕ, Function.Injective pos → ∃ k0 r : ℕ, c * n < r ∧
    2 ^ r ≤ cutWidth (fun z => CNFSat z (formulaOf w)) (fun v => pos v < k0) ∧
    (∀ D : OBDD (Fin n) pos, D.Computes (fun z => CNFSat z (formulaOf w)) → 2 ^ r ≤ D.N + 2) ∧
    ∀ {ι : Type} (s : Finset ι) (P Q : ι → (Fin n → Bool) → Prop),
      (∀ x y, CNFSat (merge (fun v => pos v < k0) x y) (formulaOf w) ↔
        ∃ j ∈ s, P j x ∧ Q j y) → 2 ^ r ≤ s.card

/-- **Deterministic assembly.** -/
theorem GenEvent.final {k t0 B R n m : ℕ} {β ρ d δ : ℝ} {w : Fin m → Vendor.Clause n k}
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (hB : 1 ≤ B) (hdβ : 1 / β < d)
    (ht0 : δ * n - 1 ≤ t0) (hρt : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0) (hn4 : 4 ≤ δ * n)
    (h : GenEvent β t0 B R ((d - 1 / β) * δ / 4) w)
    (hsub : ∀ T ⊆ formulaOf w, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    (hD : DenseEvent d (formulaOf w)) :
    FinalObddEvent ((d - 1 / β) * δ / (3 * B)) w := by
  obtain ⟨hexp, Bad, hball, hBad⟩ := h
  obtain ⟨W, hW, hWd⟩ := hD
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set κ := d - 1 / β with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have ht01 : 1 ≤ t0 := by
    have : (1 : ℝ) ≤ t0 := by linarith
    exact_mod_cast this
  have h3 : κ * 4 ≤ κ * (δ * n) := mul_le_mul_of_nonneg_left hn4 hκ0.le
  have hnum : κ * δ / 2 * n ≤ κ * t0 - Bad.card := by
    have h1 : κ * (δ * n - 1) ≤ κ * t0 := mul_le_mul_of_nonneg_left ht0 hκ0.le
    linarith
  refine ⟨propFinal_sat _ ρ hρ1 hsub, fun pos hpos => ?_⟩
  obtain ⟨k0, q, hq, hcert⟩ := propFinal_cert (formulaOf w) (formulaOf w) W Bad subset_rfl hW k
    (formulaOf_proper w) (formulaOf_vars_card w) β ρ d t0 R B hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ hρt
    ht01 hdβ hexp hball hsub hWd pos hpos
  have hcq : κ * δ / (3 * B) * n < q := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨k0, q, hcq, hcert.width, fun D hDc => hcert.width.trans (D.cutWidth_le hDc k0),
    fun s P Q hcov => hcert.rect s P Q hcov⟩

open Classical in
/-- **Theorem `thm:final`, OBDD part, modulo its two imports in this model.** -/
theorem random_kcnf_final_obdd (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℝ) (hd : 1 / betaK k < d)
    (hS : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if ∀ T ⊆ formulaOf w, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) then (0:ℝ) else 1))
      atTop (nhds 0))
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if DenseEvent d (formulaOf w) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if FinalObddEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨p1, p2, -, -, p5, p6, -, -⟩ := fixed_params hk
  have hβ0 : (0 : ℝ) < betaK k := by linarith
  have hinv0 : (0 : ℝ) < 1 / betaK k := by positivity
  have hinv1 : 1 / betaK k < 1 := by rw [div_lt_one hβ0]; exact p1
  obtain ⟨hδ0, hδ1⟩ := expDelta_pos_le_one hα.le p1.le k
  -- a dense part of density `> d` is one of density `> min d 1`
  set d' := min d 1 with hd'
  have hd'β : 1 / betaK k < d' := lt_min hd hinv1
  have hd'1 : d' ≤ 1 := min_le_right _ _
  have hd'd : d' ≤ d := min_le_left _ _
  set R := max (RK k) ⌈((k : ℝ) * ρ - 1) / (1 - ρ)⌉₊ with hR
  have hRK : RK k ≤ R := le_max_left _ _
  have hRKr : (RK k : ℝ) ≤ R := by exact_mod_cast hRK
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hκ0 : 0 < d' - 1 / betaK k := by linarith
  have hε0 : 0 < (d' - 1 / betaK k) * expDelta α (betaK k) k / 4 := by positivity
  have hε1 : (d' - 1 / betaK k) * expDelta α (betaK k) k / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := ballEvent_whp k hk α hα R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(d' - 1 / betaK k) * expDelta α (betaK k) k / (3 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4) / expDelta α (betaK k) k⌉₊ ?_ (whp_and (whp_and hT hS) hD)
  rintro n hn w ⟨⟨hBall, hsub⟩, W, hW, hWd⟩
  have hM : (R : ℝ) + 4 ≤ expDelta α (betaK k) k * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4) / expDelta α (betaK k) k⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have ht0 : expDelta α (betaK k) k * n - 1 ≤ (⌊expDelta α (betaK k) k * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDelta α (betaK k) k * n)
    linarith
  have hDense : DenseEvent d' (formulaOf w) := by
    refine ⟨W, hW, lt_of_le_of_lt ?_ hWd⟩
    exact mul_le_mul_of_nonneg_right hd'd (Nat.cast_nonneg _)
  exact hBall.gen.final p1 p2 hρ0 hρ1 (p5.trans hRK) (p6.trans hRKr) hRρ hB hd'β ht0
    (by linarith) (by linarith) hsub hDense

end ObddLB
