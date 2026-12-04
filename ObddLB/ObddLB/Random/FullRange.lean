/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.ExpansionGen
import ObddLB.Random.FPS

/-!
# The compilation lower bound and the final OBDD on their full density ranges

With expansion at a general rate (`Random/ExpansionGen.lean`), a dense part of density
`> 1/(k−1)` suffices, in place of `> 1/(k − 5/4)`.

* `rate_params`: for `d > 1/(k−1)` there are a rate `β ∈ (max(k/2, 1/d), k−1)` and an integer
  `q ≥ 1/(k−1−β)`.
* **`random_kcnf_compile_dense`** (paper Theorem `thm:threshold` (i), modulo the dense part):
  for `k ≥ 3` and `α > 0`, if with probability tending to `1` the formula has a subfamily of
  density `> d` for a constant `d > 1/(k−1)`, then there is `c > 0` such that, with
  probability tending to `1`, every OBDD(∧, r) derivation that builds `⋀ F` has an
  intermediate line whose OBDD has at least `2^{cn} − 2` internal nodes.
* **`random_kcnf_compile_above`**: for `α > 1/(k−1)` the hypothesis holds (the formula is its
  own dense part), so the statement is unconditional there.
* **`random_kcnf_final_obdd_full`**, **`random_kcnf_final_obdd_fps_full`** (paper Theorem
  `thm:final`, OBDD part): as `random_kcnf_final_obdd` and `random_kcnf_final_obdd_fps`, with
  `d > 1/(k−1)`.
-/

open Finset Filter

namespace ObddLB

/-- For `d > 1/(k−1)`: a rate `β` with `max(k/2, 1/d) < β < k − 1` and an integer `q` with
`q (k − 1 − β) ≥ 1`. -/
lemma rate_params {k : ℕ} (hk : 3 ≤ k) {d : ℝ} (hd : 1 / ((k : ℝ) - 1) < d) :
    ∃ (β : ℝ) (q : ℕ), 1 < β ∧ (k : ℝ) < 2 * β ∧ 1 / β < d ∧ 1 ≤ q ∧
      (q : ℝ) * (β + 1) + 1 ≤ q * k := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < k - 1 := by linarith
  have hd0 : 0 < d := lt_trans (by positivity) hd
  have hinvd : 1 / d < k - 1 := by
    rw [div_lt_iff₀ hd0]
    rw [div_lt_iff₀ hk1] at hd
    linarith
  have hMk : max ((k : ℝ) / 2) (1 / d) < k - 1 := max_lt (by linarith) hinvd
  obtain ⟨β, hβM, hβk1⟩ : ∃ β : ℝ, max ((k : ℝ) / 2) (1 / d) < β ∧ β < k - 1 :=
    ⟨(max ((k : ℝ) / 2) (1 / d) + (k - 1)) / 2, by linarith, by linarith⟩
  have hβ2 : (k : ℝ) / 2 < β := lt_of_le_of_lt (le_max_left _ _) hβM
  have hβd : 1 / d < β := lt_of_le_of_lt (le_max_right _ _) hβM
  have hβ1 : 1 < β := by linarith
  have hβ0 : 0 < β := by linarith
  have hκ : 0 < (k : ℝ) - 1 - β := by linarith
  refine ⟨β, ⌈1 / ((k : ℝ) - 1 - β)⌉₊, hβ1, by linarith, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hβ0]
    rw [div_lt_iff₀ hd0] at hβd
    linarith
  · exact Nat.ceil_pos.mpr (by positivity)
  · have h := Nat.le_ceil (1 / ((k : ℝ) - 1 - β))
    rw [div_le_iff₀ hκ] at h
    linarith

open Classical in
/-- **Theorem `thm:threshold` (i), modulo the dense part.** -/
theorem random_kcnf_compile_dense (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if DenseEvent d (formulaOf w) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if CompileEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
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
  obtain ⟨B, hB, hT⟩ := genEvent_whp k hk α hα β hβ1.le q hq hβq R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(ρ - 1 / β) * expDeltaQ α β k q / (6 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ ?_ (whp_and hT hD)
  rintro n hn w ⟨hG, W, hW, hWd⟩ P hP
  have hM : (R : ℝ) + 4 + 6 * B / (ρ - 1 / β) ≤ expDeltaQ α β k q * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ 6 * B / (ρ - 1 / β) := by positivity
  have ht0 : expDeltaQ α β k q * n - 1 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α β k q * n)
    linarith
  have hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * expDeltaQ α β k q * n := by
    have h2 := mul_le_mul_of_nonneg_left hM hκ0.le
    have hκne : ρ - 1 / β ≠ 0 := hκ0.ne'
    have h3 : (ρ - 1 / β) * (6 * B / (ρ - 1 / β)) = 6 * B := by
      rw [mul_comm, div_mul_cancel₀ _ hκne]
    nlinarith
  have hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card := by
    rw [ObddRDerivation.Builds] at hP
    refine ⟨W, by rw [hP]; exact hW, lt_of_le_of_lt ?_ hWd⟩
    exact mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _)
  exact hG.compile hβ1 hβk hρβ hρ1 hR1 hRβ hRρ hB ht0 (by linarith) (by linarith) hnB P hlast

open Classical in
/-- **Theorem `thm:threshold` (i) for `α > 1/(k−1)`, with no hypothesis.** -/
theorem random_kcnf_compile_above (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if CompileEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hα0 : 0 < α := lt_trans h0 hα
  exact random_kcnf_compile_dense k hk α hα0 ((1 / ((k : ℝ) - 1) + α) / 2) (by linarith)
    (denseEvent_whp k hk α _ (by linarith) (by linarith))

open Classical in
/-- **Theorem `thm:final`, OBDD part, modulo its two imports in this model, full range.** -/
theorem random_kcnf_final_obdd_full (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hS : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if ∀ T ⊆ formulaOf w, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) then (0:ℝ) else 1))
      atTop (nhds 0))
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if DenseEvent d (formulaOf w) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if FinalObddEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hinvk : 1 / ((k : ℝ) - 1) < 1 := by rw [div_lt_one hk1]; linarith
  -- a dense part of density `> d` is one of density `> min d 1`
  set d' := min d 1 with hd'
  have hd'k : 1 / ((k : ℝ) - 1) < d' := lt_min hd hinvk
  have hd'1 : d' ≤ 1 := min_le_right _ _
  have hd'd : d' ≤ d := min_le_left _ _
  obtain ⟨β, q, hβ1, hβk, hβd, hq, hβq⟩ := rate_params hk hd'k
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv0 : (0 : ℝ) < 1 / β := by positivity
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le hβ1.le k q
  set R := max 1 (max ⌈((k : ℝ) - β) / (β - 1)⌉₊ ⌈((k : ℝ) * ρ - 1) / (1 - ρ)⌉₊) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRβ : ((k : ℝ) - β) / (β - 1) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hκ0 : 0 < d' - 1 / β := by linarith
  have hε0 : 0 < (d' - 1 / β) * expDeltaQ α β k q / 4 := by positivity
  have hε1 : (d' - 1 / β) * expDeltaQ α β k q / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := genEvent_whp k hk α hα β hβ1.le q hq hβq R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(d' - 1 / β) * expDeltaQ α β k q / (3 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4) / expDeltaQ α β k q⌉₊ ?_ (whp_and (whp_and hT hS) hD)
  rintro n hn w ⟨⟨hG, hsub⟩, W, hW, hWd⟩
  have hM : (R : ℝ) + 4 ≤ expDeltaQ α β k q * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4) / expDeltaQ α β k q⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have ht0 : expDeltaQ α β k q * n - 1 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α β k q * n)
    linarith
  have hDense : DenseEvent d' (formulaOf w) := by
    refine ⟨W, hW, lt_of_le_of_lt ?_ hWd⟩
    exact mul_le_mul_of_nonneg_right hd'd (Nat.cast_nonneg _)
  exact hG.final hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ hB hβd ht0 (by linarith) (by linarith) hsub hDense

open Classical in
/-- **Theorem `thm:final`, OBDD part, modulo FPS Theorem 2.2 (in its own model) and the dense
part, full range.** As `random_kcnf_final_obdd_fps`, with `d > 1/(k−1)`. -/
theorem random_kcnf_final_obdd_fps_full (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hFPS : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun e : Fin ⌊α * n⌋₊ → Sym (Fin n) k =>
        if FPSEvent δ e then (0:ℝ) else 1)) atTop (nhds 0))
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if DenseEvent d (formulaOf w) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if FinalObddEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨δ, hδ, hF⟩ := hFPS
  have hS := subcrit_of_fps k (by omega) α hα.le δ hF
  refine random_kcnf_final_obdd_full k hk α hα (max (1 - δ) 0) (le_max_right _ _)
    (max_lt (by linarith) one_pos) d hd ?_ hD
  exact whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w h => h.herDens (by omega)) hS

end ObddLB
