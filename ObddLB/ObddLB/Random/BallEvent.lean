/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Main

/-!
# The expansion and ball event with a free radius and a free `ε₀`

* `BallEvent k t0 B R ε₀ w`: expansion at `t0` (rate `β = k − 5/4`) and a set `Bad` of at most
  `ε₀ n` clauses outside which every `2R`-ball has at most `B` clauses.
* `ballEvent_whp`: for every `k ≥ 3`, `α > 0`, radius `R` and `0 < ε₀ ≤ 1` there is `B ≥ 1` with
  `P(BallEvent k ⌊δ n⌋₊ B R ε₀) → 1`, `δ = expDelta α (k − 5/4) k`. This is paper Lemma
  `lem:balls` assembled with Lemma `lem:exp`, for every `R` and `ε₀`.
-/

open Finset Filter

namespace ObddLB

/-- Expansion at `t0` (rate `β = k − 5/4`), and a ball event with at most `ε₀ n` bad clauses. -/
def BallEvent (k t0 B R : ℕ) (ε0 : ℝ) {n m : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  (∀ T ⊆ formulaOf w, T.card ≤ t0 → betaK k * (T.card : ℝ) ≤ ((varsOf T).card : ℝ)) ∧
  ∃ Bad : Finset (Clause (Fin n)),
    (∀ C ∈ formulaOf w, C ∉ Bad → (ball (formulaOf w) (2 * R) C).card ≤ B) ∧
    (Bad.card : ℝ) ≤ ε0 * n

open Classical in
/-- **The probabilistic inputs with a free `ε₀`** (a parametric copy of `dsEvent_whp`). -/
theorem ballEvent_whp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) (R : ℕ) (ε0 : ℝ)
    (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) :
    ∃ B : ℕ, 1 ≤ B ∧
      Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if BallEvent k ⌊expDelta α (betaK k) k * n⌋₊ B R ε0 w then (0:ℝ) else 1))
        atTop (nhds 0) := by
  obtain ⟨p1, -, -, -, -, -, -, -⟩ := fixed_params hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < k := by omega
  set β := betaK k with hβdef
  have hβ1 : 1 ≤ β := p1.le
  have hβk : β + 5 / 4 ≤ k := by rw [hβdef, betaK]; linarith
  set A := expA α β k with hAdef
  set δ := expDelta α β k with hδdef
  have hδ0 : 0 < δ := by
    rw [hδdef, expDelta]
    exact div_pos one_pos (mul_pos (mul_pos (by norm_num)
      (pow_pos (by linarith [one_le_expA hα.le hβ1 k]) 4)) (by linarith))
  set d0 := d0Of k R α ε0 with hd0def
  set B := Bnd k d0 R with hBdef
  set x := ε0 / (B : ℝ) with hxdef
  obtain ⟨hd01, hx0, hx1, hD2, ha, hr1, hγ⟩ :=
    d0Of_spec k R (by omega) hα hε0 hε1 hd0def (D := (d0 : ℝ) + 1) rfl hxdef
  have hkd : 1 ≤ k * d0 := by
    have := Nat.mul_le_mul (show 1 ≤ k by omega) hd01
    simpa using this
  have hB1 : 1 ≤ B := by
    rw [hBdef, Bnd]
    have := Nat.mul_le_mul (show 1 ≤ 2 * R + 1 by omega) (Nat.one_le_pow (2 * R) _ hkd)
    simpa using this
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  refine ⟨B, hB1, ?_⟩
  have hg : Tendsto (fun n : ℕ => 32 * A ^ 4 * β / (n : ℝ) + Real.exp (-(x / (4 * k)) * n))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 32 * A ^ 4 * β / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => Real.exp (-(x / (4 * k)) * n)) atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact Tendsto.const_mul_atTop_of_neg (by
        have : 0 < x / (4 * k) := by positivity
        linarith) tendsto_natCast_atTop_atTop
    have := h1.add h2
    rwa [add_zero] at this
  apply squeeze_zero' (Eventually.of_forall fun n =>
    Vendor.favg_nonneg fun w => by split_ifs <;> norm_num) _ hg
  set N : ℕ := k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ with hNdef
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (N : ℝ) = k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ := by rw [hNdef]; push_cast; ring
  have c1 := Nat.le_ceil (((d0 : ℝ) + 1) / x)
  have z1 : (0 : ℝ) ≤ ⌈((d0 : ℝ) + 1) / x⌉₊ := Nat.cast_nonneg _
  have hkn : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hxn : (d0 : ℝ) + 1 ≤ x * n := by
    have : ((d0 : ℝ) + 1) / x ≤ n := by linarith
    rw [div_le_iff₀ hx0] at this; linarith
  set m := ⌊α * n⌋₊ with hmdef
  have hm : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  set t0 := ⌊δ * n⌋₊ with ht0def
  have ht0le : (t0 : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hpt : ∀ w : Fin m → Vendor.Clause n k,
      (if BallEvent k t0 B R ε0 w then (0:ℝ) else 1) ≤
        (if ExpFail β t0 w then (1:ℝ) else 0) +
          (if x * n < heavyInc w d0 then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : ExpFail β t0 w
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    by_cases h2 : x * n < heavyInc w d0
    · rw [ite_eq_left h2]; split_ifs <;> norm_num
    rw [ite_eq_right h1, ite_eq_right h2]
    suffices hH : BallEvent k t0 B R ε0 w by rw [ite_eq_left hH]; norm_num
    have hF : ∀ C ∈ formulaOf w, C.vars.card ≤ k := fun C hC =>
      (formulaOf_vars_card w C hC).le
    have hbad := bad_card_le (formulaOf w) (degW w) d0 k R (formulaOf_deg_le w) hF hkd
    have hbad' : ((Bad (formulaOf w) (degW w) d0 R).card : ℝ) ≤ ε0 * n := by
      have e1 : ((Bad (formulaOf w) (degW w) d0 R).card : ℝ) ≤ B * heavyInc w d0 := by
        exact_mod_cast hbad
      have e2 : (heavyInc w d0 : ℝ) ≤ x * n := not_lt.mp h2
      have e3 : (B : ℝ) * (x * n) = ε0 * n := by rw [hxdef]; field_simp
      calc _ ≤ (B : ℝ) * heavyInc w d0 := e1
        _ ≤ B * (x * n) := mul_le_mul_of_nonneg_left e2 hBpos.le
        _ = ε0 * n := e3
    exact ⟨formulaOf_expansion (idxExp_of_not_expFail h1), Bad (formulaOf w) (degW w) d0 R,
      fun C hC hCB => ball_card_le_of_not_bad (formulaOf w) (degW w) d0 k R
        (formulaOf_deg_le w) hF hkd C hC hCB, hbad'⟩
  calc Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        if BallEvent k t0 B R ε0 w then (0:ℝ) else 1)
      ≤ Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
          (if ExpFail β t0 w then (1:ℝ) else 0) +
            (if x * n < heavyInc w d0 then (1:ℝ) else 0)) := Vendor.favg_mono hpt
    _ = Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) +
          Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
            if x * n < heavyInc w d0 then (1:ℝ) else 0) := Vendor.favg_add _ _
    _ ≤ 32 * A ^ 4 * β / n + Real.exp (-(x / (4 * k)) * n) := by
        gcongr
        · exact expFail_prob_le hα.le hβ1 hβk hkn hn0 hm t0 ht0le
        · exact heavy_prob_le hkpos hkn hn0 hα hm d0 hx0 hx1 hD2 ha hr1 hγ hxn

end ObddLB
