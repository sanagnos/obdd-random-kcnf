/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Signs

/-!
# The compilation lower bound with the intermediate line exported

`CompileEvent` (in `Random/Compile.lean`) records a line strictly before the last. The paper
says more: the line found is *intermediate*, its label differs from the final label and is
sub-critical, so it does not contain the dense part. `ObddRDerivation.wide_of_dense` proves
this; here it is carried to the random statements, and the lower bound is stated in its robust
form, for every derivation whose final label contains a dense part.

* `GenEvent.compile_strong`: `GenEvent.compile` with the label of the line found exported.
* `DenseCompileEvent d c w`: every OBDD(∧, r) derivation from `F` whose final label contains a
  subfamily of density `> d` has a line `j` strictly before the last with at least
  `2^r − 2` internal nodes, `r > c n`, whose label differs from the final label and has
  hereditary density `≤ d` (so it contains no subfamily of density `> d`).
* **`random_kcnf_dense_compile_allsigns`**, **`random_kcnf_dense_compile`** (paper Corollary
  `cor:compile`, first part, on the random formula; the robust form of Theorem
  `thm:threshold` (i)): for `k ≥ 3`, `α > 0` and `d > 1/(k−1)` there is `c > 0` with
  `DenseCompileEvent d c` with probability tending to `1`, for every signing. **No hypothesis
  is imported**: the dense part is a hypothesis on the derivation.
* `InterCompileEvent d c w`: the same conclusion for every derivation that builds `⋀ F`.
* **`random_kcnf_compile_dense_inter_allsigns`** (Theorem `thm:threshold` (i) modulo the dense
  part) and **`random_kcnf_compile_above_inter_allsigns`** (for `α > 1/(k−1)`, no
  hypothesis; this contains the second part of Corollary `cor:compile`), with their
  fixed-signs corollaries.
-/

open Finset Filter

namespace ObddLB

section Intermediate

open Classical

variable {n m k : ℕ}

/-- `GenEvent.compile`, exporting that the label of the line found differs from the final label
and has hereditary density at most `ρ`. -/
theorem GenEvent.compile_strong {k t0 B R n m : ℕ} {β ρ δ : ℝ} {w : Fin m → Vendor.Clause n k}
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρβ : 1 / β < ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (hB : 1 ≤ B) (ht0 : δ * n - 1 ≤ t0) (hρt : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hn4 : 4 ≤ δ * n) (hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * δ * n)
    (h : GenEvent β t0 B R ((ρ - 1 / β) * δ / 4) w)
    (P : ObddRDerivation (formulaOf w))
    (hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), (ρ - 1 / β) * δ / (6 * B) * n < r ∧
      2 ^ r ≤ (P.line j).N + 2 ∧ j < Fin.last P.len ∧
      P.label j ≠ P.label (Fin.last P.len) ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) := by
  obtain ⟨hexp, Bad, hball, hBad⟩ := h
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv : (0 : ℝ) < 1 / β := by positivity
  have hρ0 : 0 ≤ ρ := by linarith
  set κ := ρ - 1 / β with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hnum : κ * δ / 2 * n ≤ κ * t0 - Bad.card := by
    have h1 : κ * (δ * n - 1) ≤ κ * t0 := mul_le_mul_of_nonneg_left ht0 hκ0.le
    have h3 : κ * 4 ≤ κ * (δ * n) := mul_le_mul_of_nonneg_left hn4 hκ0.le
    linarith
  have hθle : κ * δ / (6 * B) * n ≤ (κ * t0 - Bad.card) / (3 * B) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 6 * B)
    linarith
  have hθ1 : 1 ≤ (κ * t0 - Bad.card) / (3 * B) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨j, r, hr, hN, hsub, hne, hlt⟩ := P.wide_of_dense k (formulaOf_proper w)
    (formulaOf_vars_card w) β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ hρt hρβ hexp Bad B hB hball
    hθ1 hlast
  exact ⟨j, r, lt_of_le_of_lt hθle hr, hN, hlt, hne, hsub⟩

/-- Every OBDD(∧, r) derivation whose final label contains a subfamily of density `> d` has an
intermediate line with at least `2^r − 2` internal nodes, `r > c n`: the line is strictly
before the last, its label differs from the final label, and its label has hereditary density
at most `d`. -/
def DenseCompileEvent (d c : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ P : ObddRDerivation (formulaOf w),
    (∃ W ⊆ P.label (Fin.last P.len), d * ((varsOf W).card : ℝ) < W.card) →
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2 ∧
      j < Fin.last P.len ∧ P.label j ≠ P.label (Fin.last P.len) ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ d * ((varsOf T).card : ℝ)

/-- The same conclusion for every derivation that builds `⋀ F`. -/
def InterCompileEvent (d c : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ P : ObddRDerivation (formulaOf w), P.Builds →
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2 ∧
      j < Fin.last P.len ∧ P.label j ≠ formulaOf w ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ d * ((varsOf T).card : ℝ)

lemma DenseCompileEvent.inter {d c : ℝ} {w : Fin m → Vendor.Clause n k}
    (h : DenseCompileEvent d c w) (hD : DenseEvent d (formulaOf w)) :
    InterCompileEvent d c w := by
  intro P hP
  rw [ObddRDerivation.Builds] at hP
  obtain ⟨W, hW, hWd⟩ := hD
  obtain ⟨j, r, hr, hN, hlt, hne, hsub⟩ := h P ⟨W, by rw [hP]; exact hW, hWd⟩
  exact ⟨j, r, hr, hN, hlt, fun h => hne (h.trans hP.symm), hsub⟩

/-- **The core.** With probability tending to `1`, for every signing: the robust compilation
lower bound holds, and a dense set of clause positions is a dense subfamily. -/
theorem dense_compile_core (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (fun w' => DenseCompileEvent d c w' ∧
          (SuppDense d w' → DenseEvent d (formulaOf w'))) w then (0:ℝ) else 1))
      atTop (nhds 0) := by
  obtain ⟨β, q, hβ1, hβk, hβd, hq, hβq⟩ := rate_params hk hd
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv0 : (0 : ℝ) < 1 / β := by positivity
  have hinv1 : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ1
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le hβ1.le k q
  obtain ⟨ρ, hρβ, hρ1, hρd⟩ : ∃ ρ : ℝ, 1 / β < ρ ∧ ρ < 1 ∧ ρ < d := by
    have hmin : 1 / β < min 1 d := lt_min hinv1 hβd
    exact ⟨(1 / β + min 1 d) / 2, by linarith,
      by linarith [min_le_left (1 : ℝ) d], by linarith [min_le_right (1 : ℝ) d]⟩
  set R := max 1 (max ⌈((k : ℝ) - β) / (β - 1)⌉₊ ⌈((k : ℝ) * ρ - 1) / (1 - ρ)⌉₊) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRβ : ((k : ℝ) - β) / (β - 1) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hκ0 : 0 < ρ - 1 / β := by linarith
  have hκ1 : ρ - 1 / β ≤ 1 := by linarith
  have hε0 : 0 < (ρ - 1 / β) * expDeltaQ α β k q / 4 := by positivity
  have hε1 : (ρ - 1 / β) * expDeltaQ α β k q / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := suppEvent_whp k hk α hα β hβ1.le q hq hβq R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(ρ - 1 / β) * expDeltaQ α β k q / (6 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ ?_ hT
  rintro n hn w ⟨hE, hG⟩ w' hw'
  have hM : (R : ℝ) + 4 + 6 * B / (ρ - 1 / β) ≤ expDeltaQ α β k q * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hq0 : (0 : ℝ) ≤ 6 * B / (ρ - 1 / β) := by positivity
  have ht0 : expDeltaQ α β k q * n - 1 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α β k q * n)
    linarith
  have ht02 : 2 ≤ ⌊expDeltaQ α β k q * n⌋₊ := by
    have : (2 : ℝ) ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * expDeltaQ α β k q * n := by
    have h2 := mul_le_mul_of_nonneg_left hM hκ0.le
    have hκne : ρ - 1 / β ≠ 0 := hκ0.ne'
    have h3 : (ρ - 1 / β) * (6 * B / (ρ - 1 / β)) = 6 * B := by
      rw [mul_comm, div_mul_cancel₀ _ hκne]
    nlinarith
  have hE' : ¬ ExpFail β ⌊expDeltaQ α β k q * n⌋₊ w' := fun h => hE (hw'.expFail_iff.mp h)
  refine ⟨fun P hlast => ?_, fun hSD => hSD.dense hE' ht02 hβk⟩
  obtain ⟨W, hW, hWd⟩ := hlast
  have hlast' : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card :=
    ⟨W, hW, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _)) hWd⟩
  obtain ⟨j, r, hr, hN, hlt, hne, hsub⟩ := (hG w' hw').compile_strong hβ1 hβk hρβ hρ1 hR1 hRβ
    hRρ hB ht0 (by linarith) (by linarith) hnB P hlast'
  exact ⟨j, r, hr, hN, hlt, hne, fun T hT =>
    (hsub T hT).trans (mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _))⟩

/-- **Corollary `cor:compile`, first part, on the random formula, for every signing** (the
robust form of Theorem `thm:threshold` (i)). For `k ≥ 3`, `α > 0` and `d > 1/(k−1)`, with
probability tending to `1`, for every signing: every OBDD(∧, r) derivation whose final label
contains a subfamily of density `> d` has an intermediate line whose OBDD has at least
`2^{cn} − 2` internal nodes. No hypothesis is imported. -/
theorem random_kcnf_dense_compile_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (DenseCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := dense_compile_core k hk α hα d hd
  exact ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw w' hw' => (hw w' hw').1) h⟩

/-- The same for the formula as drawn. -/
theorem random_kcnf_dense_compile (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if DenseCompileEvent d c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := random_kcnf_dense_compile_allsigns k hk α hα d hd
  exact ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

/-- **Theorem `thm:threshold` (i), for every signing, modulo the dense part, with the
intermediate line exported.** -/
theorem random_kcnf_compile_dense_inter_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (InterCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := dense_compile_core k hk α hα d hd
  refine ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0 ?_
    (whp_and h hD)⟩
  rintro n - w ⟨hw, hSD⟩ w' hw'
  obtain ⟨h1, h2⟩ := hw w' hw'
  exact h1.inter (h2 (hw'.suppDense_iff.mpr hSD))

/-- **Theorem `thm:threshold` (i) for `α > 1/(k−1)`, for every signing, with no hypothesis and
with the intermediate line exported.** The density `d` of the theorem lies strictly between
`1/(k−1)` and `α`. This contains the second part of Corollary `cor:compile`. -/
theorem random_kcnf_compile_above_inter_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ d c : ℝ, 1 / ((k : ℝ) - 1) < d ∧ d < α ∧ 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (InterCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hα0 : 0 < α := lt_trans h0 hα
  set d := (1 / ((k : ℝ) - 1) + α) / 2 with hd
  have hd1 : 1 / ((k : ℝ) - 1) < d := by rw [hd]; linarith
  have hdα : d < α := by rw [hd]; linarith
  have hd0 : 0 ≤ d := by linarith
  have hzero : Tendsto (fun n : ℕ => Vendor.favg
      (fun _ : Fin ⌊α * n⌋₊ → Vendor.Clause n k => if True then (0:ℝ) else 1))
      atTop (nhds 0) := by
    simp [Vendor.favg]
  have hSD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0) := by
    refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
      (E₁ := fun _ _ => True) ⌈1 / (α - d)⌉₊ ?_ hzero
    intro n hn w _
    apply suppDense_univ hd0
    have h1 : 1 / (α - d) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [div_le_iff₀ (by linarith)] at h1
    have := Nat.lt_floor_add_one (α * n)
    nlinarith
  obtain ⟨c, hc, h⟩ := random_kcnf_compile_dense_inter_allsigns k hk α hα0 d hd1 hSD
  exact ⟨d, c, hd1, hdα, hc, h⟩

/-- `random_kcnf_compile_dense_inter_allsigns` for the formula as drawn. -/
theorem random_kcnf_compile_dense_inter (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if InterCompileEvent d c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := random_kcnf_compile_dense_inter_allsigns k hk α hα d hd hD
  exact ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

/-- `random_kcnf_compile_above_inter_allsigns` for the formula as drawn. -/
theorem random_kcnf_compile_above_inter (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ d c : ℝ, 1 / ((k : ℝ) - 1) < d ∧ d < α ∧ 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if InterCompileEvent d c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨d, c, h1, h2, hc, h⟩ := random_kcnf_compile_above_inter_allsigns k hk α hα
  exact ⟨d, c, h1, h2, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

end Intermediate

end ObddLB
