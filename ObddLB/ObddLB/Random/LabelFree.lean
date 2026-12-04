/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Redundancy
import ObddLB.Random.Intermediate

/-!
# The compilation lower bound without labels (paper Theorem `thm:threshold` (i))

`InterCompileEvent` (in `Random/Intermediate.lean`) is about derivations that *build* `⋀ F`:
the designated label of the last line is `F`. That is a property of the derivation. Here the
hypothesis is on the function only: some line *computes* `⋀ F`. Lemma R
(`ObddLB/Redundancy.lean`) turns this into the hypothesis of the robust form: a label that
implies `⋀ F` contains a dense part.

* `ObddRDerivation.trunc P e`: the derivation `P` cut after line `e`.
* `GenEvent.compile_labelfree`: the deterministic assembly.
* `LabelFreeCompileEvent d c w`: in every OBDD(∧, r) derivation from `F`, every line `e` that
  computes `⋀ F` is preceded by a line `j < e` with at least `2^r − 2` internal nodes,
  `r > c n`, such that line `j` does **not** compute `⋀ F` and its label has hereditary
  density `≤ d`. No condition is put on the labels of the derivation.

  "Intermediate" therefore means: strictly earlier than the line that computes `⋀ F`, and
  computing a different function. Taking `e` to be the first line that computes `⋀ F` shows
  that the line found comes before every line that computes `⋀ F`; taking `e` to be the last
  line gives the statement for derivations whose last line computes `⋀ F`.
* **`random_kcnf_labelfree_dense_allsigns`**: for `k ≥ 3`, `α > 0` and `d > 1/(k−1)`, if
  w.h.p. some set of clause positions has density `> d` (`SuppDense d`, the same hypothesis as
  `random_kcnf_compile_dense_inter_allsigns`), then there is `c > 0` with
  `LabelFreeCompileEvent d c` w.h.p., for every signing.
* **`random_kcnf_labelfree_above_allsigns`**: for `α > 1/(k−1)` the hypothesis holds, so the
  statement has no hypothesis there.
* `random_kcnf_labelfree_dense`, `random_kcnf_labelfree_above`: the same for the formula as
  drawn.

No existing statement is changed.
-/

open Finset Filter

namespace ObddLB

namespace ObddRDerivation

variable {α : Type*} [DecidableEq α] [Fintype α] {F : Finset (Clause α)}

/-- The derivation cut after line `e`. -/
def trunc (P : ObddRDerivation F) (e : Fin (P.len + 1)) : ObddRDerivation F where
  len := e.1
  ord j := P.ord ⟨j.1, lt_of_lt_of_le j.2 e.2⟩
  ord_inj j := P.ord_inj _
  line j := P.line ⟨j.1, lt_of_lt_of_le j.2 e.2⟩
  label j := P.label ⟨j.1, lt_of_lt_of_le j.2 e.2⟩
  step j := by
    rcases P.step ⟨j.1, lt_of_lt_of_le j.2 e.2⟩ with
      ⟨C, hC, h, hf⟩ | ⟨i₁, i₂, h₁, h₂, ho, h, hf⟩ | ⟨i, hi, h, hf⟩
    · exact Or.inl ⟨C, hC, h, hf⟩
    · have b₁ : i₁.1 < e.1 + 1 := lt_trans (Fin.lt_def.mp h₁) j.2
      have b₂ : i₂.1 < e.1 + 1 := lt_trans (Fin.lt_def.mp h₂) j.2
      exact Or.inr (Or.inl ⟨⟨i₁.1, b₁⟩, ⟨i₂.1, b₂⟩, Fin.lt_def.mpr (Fin.lt_def.mp h₁),
        Fin.lt_def.mpr (Fin.lt_def.mp h₂), ho, h, hf⟩)
    · have b : i.1 < e.1 + 1 := lt_trans (Fin.lt_def.mp hi) j.2
      exact Or.inr (Or.inr ⟨⟨i.1, b⟩, Fin.lt_def.mpr (Fin.lt_def.mp hi), h, hf⟩)

end ObddRDerivation

section LabelFree

open Classical

variable {n m k : ℕ}

/-- **Deterministic assembly.** On `GenEvent`, if `F` has a subfamily of density `> ρ`, every
line `e` that computes `⋀ F` is preceded by a wide line that does not compute `⋀ F` and whose
label has hereditary density `≤ ρ`. -/
theorem GenEvent.compile_labelfree {k t0 B R n m : ℕ} {β ρ δ : ℝ}
    {w : Fin m → Vendor.Clause n k} (hk2 : 2 ≤ k)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρβ : 1 / β < ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (hB : 1 ≤ B) (ht0 : δ * n - 1 ≤ t0) (hρt : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hρt2 : ρ * ((t0 : ℝ) + k - 1) < t0)
    (hn4 : 4 ≤ δ * n) (hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * δ * n)
    (h : GenEvent β t0 B R ((ρ - 1 / β) * δ / 4) w)
    (hD : DenseEvent ρ (formulaOf w))
    (P : ObddRDerivation (formulaOf w)) (e : Fin (P.len + 1))
    (he : ∀ z, (P.line e).fn z ↔ CNFSat z (formulaOf w)) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), (ρ - 1 / β) * δ / (6 * B) * n < r ∧
      2 ^ r ≤ (P.line j).N + 2 ∧ j < e ∧
      ¬ (∀ z, (P.line j).fn z ↔ CNFSat z (formulaOf w)) ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) := by
  have hβ0 : (0 : ℝ) < β := by linarith
  have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρβ.le
  obtain ⟨W, hW, hWd⟩ := hD
  -- Corollary R: a line that computes `⋀ F` has a label with a dense part.
  have key : ∀ i : Fin (P.len + 1), (∀ z, (P.line i).fn z ↔ CNFSat z (formulaOf w)) →
      ∃ W' ⊆ P.label i, ρ * ((varsOf W').card : ℝ) < W'.card := fun i hi =>
    dense_of_implies k hk2 (formulaOf_proper w) (formulaOf_vars_card w) β t0 hβk h.1 ρ hρ0
      hρ1.le hρt2 (P.toRDerivation.label_subset i) hW hWd
      (fun z hz C hC => (hi z).mp ((P.fn_label i z).mpr hz) C (hW hC))
  obtain ⟨j, r, hr, hN, hlt, -, hsub⟩ := h.compile_strong hβ1 hβk hρβ hρ1 hR1 hRβ hRρ hB ht0
    hρt hn4 hnB (P.trunc e) (key e he)
  refine ⟨⟨j.1, lt_of_lt_of_le j.2 e.2⟩, r, hr, hN, Fin.lt_def.mpr (Fin.lt_def.mp hlt), ?_,
    hsub⟩
  intro hj
  obtain ⟨W', hW', hd'⟩ := key _ hj
  exact absurd (hsub W' hW') (not_le.mpr hd')

/-- In every OBDD(∧, r) derivation from `F`, every line `e` that computes `⋀ F` is preceded
by a line `j < e` with at least `2^r − 2` internal nodes, `r > c n`, that does not compute
`⋀ F` and whose label has hereditary density at most `d`. -/
def LabelFreeCompileEvent (d c : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ (P : ObddRDerivation (formulaOf w)) (e : Fin (P.len + 1)),
    (∀ z, (P.line e).fn z ↔ CNFSat z (formulaOf w)) →
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2 ∧ j < e ∧
      ¬ (∀ z, (P.line j).fn z ↔ CNFSat z (formulaOf w)) ∧
      ∀ T ⊆ P.label j, (T.card : ℝ) ≤ d * ((varsOf T).card : ℝ)

/-- **The core.** With probability tending to `1`, for every signing: if some set of clause
positions has density `> d`, the label-free compilation lower bound holds. -/
theorem labelfree_core (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (fun w' => SuppDense d w' → LabelFreeCompileEvent d c w') w
          then (0:ℝ) else 1))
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
  have hρ0 : 0 ≤ ρ := by linarith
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
  rintro n hn w ⟨hE, hG⟩ w' hw' hSD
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
  -- the scale of Corollary R: `ρ (t0 + k − 1) < t0`
  have hρt2 : ρ * ((⌊expDeltaQ α β k q * n⌋₊ : ℝ) + k - 1) <
      (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have h1ρ : (0 : ℝ) < 1 - ρ := by linarith
    have h1 : (k : ℝ) * ρ - 1 ≤ R * (1 - ρ) := (div_le_iff₀ h1ρ).mp hRρ
    have h2 : (R : ℝ) + 3 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 h1ρ.le
    nlinarith
  -- the dense part of `F`, at density `ρ ≤ d`
  obtain ⟨W, hW, hWd⟩ := hSD.dense hE' ht02 hβk
  have hDρ : DenseEvent ρ (formulaOf w') :=
    ⟨W, hW, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _)) hWd⟩
  intro P e he
  obtain ⟨j, r, hr, hN, hlt, hne, hsub⟩ := (hG w' hw').compile_labelfree (by omega) hβ1 hβk
    hρβ hρ1 hR1 hRβ hRρ hB ht0 (by linarith) hρt2 (by linarith) hnB hDρ P e he
  exact ⟨j, r, hr, hN, hlt, hne, fun T hT =>
    (hsub T hT).trans (mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _))⟩

/-- **Theorem `thm:threshold` (i) without labels, for every signing, modulo the dense part.**
For `k ≥ 3`, `α > 0` and `d > 1/(k−1)`: if with probability tending to `1` some set of clause
positions has density `> d`, then there is `c > 0` such that, with probability tending to `1`,
for every signing, in every OBDD(∧, r) derivation from `F` every line that computes `⋀ F` is
preceded by a line with at least `2^{cn} − 2` internal nodes that does not compute `⋀ F`. -/
theorem random_kcnf_labelfree_dense_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (LabelFreeCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := labelfree_core k hk α hα d hd
  refine ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0 ?_
    (whp_and h hD)⟩
  rintro n - w ⟨hw, hSD⟩ w' hw'
  exact hw w' hw' (hw'.suppDense_iff.mpr hSD)

/-- **Theorem `thm:threshold` (i) without labels for `α > 1/(k−1)`, for every signing, with
no hypothesis.** The density `d` of the event lies strictly between `1/(k−1)` and `α`. -/
theorem random_kcnf_labelfree_above_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ d c : ℝ, 1 / ((k : ℝ) - 1) < d ∧ d < α ∧ 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (LabelFreeCompileEvent d c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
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
  obtain ⟨c, hc, h⟩ := random_kcnf_labelfree_dense_allsigns k hk α hα0 d hd1 hSD
  exact ⟨d, c, hd1, hdα, hc, h⟩

/-- `random_kcnf_labelfree_dense_allsigns` for the formula as drawn. -/
theorem random_kcnf_labelfree_dense (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if LabelFreeCompileEvent d c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := random_kcnf_labelfree_dense_allsigns k hk α hα d hd hD
  exact ⟨c, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

/-- `random_kcnf_labelfree_above_allsigns` for the formula as drawn. -/
theorem random_kcnf_labelfree_above (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ d c : ℝ, 1 / ((k : ℝ) - 1) < d ∧ d < α ∧ 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if LabelFreeCompileEvent d c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨d, c, h1, h2, hc, h⟩ := random_kcnf_labelfree_above_allsigns k hk α hα
  exact ⟨d, c, h1, h2, hc, whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

end LabelFree

end ObddLB
