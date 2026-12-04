/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.DegreeBound
import ObddLB.TheoremD

/-!
# Random k-CNFs: the main theorem

Model: `w : Fin m → Vendor.Clause n k` uniformly (i.i.d. uniform proper `k`-clauses with
fair signs, with replacement), `m = ⌊α n⌋₊`, the formula is `formulaOf w`. Probabilities
are `Vendor.favg` of indicators.

Fixed parameters: `β = k − 5/4`, `ρ = 4/5`, `R = 4k − 5`.

* `HypEvent k t0 B c w`: the deterministic hypotheses of `theoremD` for `formulaOf w`
  with these parameters, `t0`, ball bound `B`, and `θ ≥ c n`, `θ ≥ 1`.
* `HypEvent.wide`: on `HypEvent`, every OBDD(∧) refutation in every order has a line of
  width `2^r` at some threshold cut, with `r > c n` (by `theoremD`).
* `hypEvent_whp`: for `k ≥ 3`, `α > 0` there are `δ > 0`, `B ≥ 1`, `c > 0` with
  `P(HypEvent k ⌊δ n⌋₊ B c w) → 1`.
* `random_kcnf_obdd_lb`: the main theorem.
-/

open Finset Filter

namespace ObddLB

/-- `β = k − 5/4`. -/
noncomputable def betaK (k : ℕ) : ℝ := k - 5 / 4

/-- `ρ = 4/5`. -/
noncomputable def rhoK : ℝ := 4 / 5

/-- `R = 4k − 5`. -/
def RK (k : ℕ) : ℕ := 4 * k - 5

/-- The fixed parameters satisfy the side conditions of `theoremD` (and `lemmaA`). -/
lemma fixed_params {k : ℕ} (hk : 3 ≤ k) :
    1 < betaK k ∧ (k : ℝ) < 2 * betaK k ∧ 0 ≤ rhoK ∧ rhoK < 1 ∧ 1 ≤ RK k ∧
      ((k : ℝ) - betaK k) / (betaK k - 1) ≤ RK k ∧
      ((k : ℝ) * rhoK - 1) / (1 - rhoK) ≤ RK k ∧ 1 / betaK k < rhoK := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hR : (RK k : ℝ) = 4 * k - 5 := by
    unfold RK
    rw [Nat.cast_sub (by omega)]
    push_cast; ring
  unfold betaK rhoK
  refine ⟨by linarith, by linarith, by norm_num, by norm_num, by unfold RK; omega, ?_, ?_, ?_⟩
  · rw [hR, div_le_iff₀ (by linarith)]
    nlinarith
  · rw [hR]; apply le_of_eq; field_simp; ring
  · rw [div_lt_iff₀ (by linarith)]; linarith

/-- The deterministic hypotheses of `theoremD` for `formulaOf w`, with `θ ≥ c n`. -/
def HypEvent (k t0 B : ℕ) (c : ℝ) {n m : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ((k : ℝ) * rhoK - 1) / (1 - rhoK) ≤ t0 ∧ 1 ≤ B ∧
  (∀ T ⊆ formulaOf w, T.card ≤ t0 → betaK k * (T.card : ℝ) ≤ ((varsOf T).card : ℝ)) ∧
  ∃ Bad : Finset (Clause (Fin n)),
    (∀ C ∈ formulaOf w, C ∉ Bad → (ball (formulaOf w) (2 * RK k) C).card ≤ B) ∧
    c * n ≤ ((rhoK - 1 / betaK k) * t0 - Bad.card) / (3 * B) ∧
    1 ≤ ((rhoK - 1 / betaK k) * t0 - Bad.card) / (3 * B)

/-- The conclusion: every refutation, in every order, has a line of width `2^r`, `r > c n`. -/
def WideEvent (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ pos : Fin n → ℕ, Function.Injective pos → ∀ P : Refutation (formulaOf w),
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), c * n < r ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => pos v < k0)

/-- On `HypEvent`, `theoremD` applies. -/
theorem HypEvent.wide {k t0 B n m : ℕ} {c : ℝ} (hk : 3 ≤ k) {w : Fin m → Vendor.Clause n k}
    (h : HypEvent k t0 B c w) : WideEvent c w := by
  obtain ⟨ht0, hB, hexp, Bad, hball, hc, hθ⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := fixed_params hk
  intro pos hpos P
  obtain ⟨j, k0, r, hr, hw⟩ := theoremD (formulaOf w) k (formulaOf_proper w)
    (formulaOf_vars_card w) (betaK k) rhoK t0 (RK k) p1 p2 p3 p4 p5 p6 p7 ht0 p8 hexp Bad B hB
    hball pos hpos hθ P
  exact ⟨j, k0, r, lt_of_le_of_lt hc hr, hw⟩

open Classical in
/-- **The probabilistic inputs.** For `k ≥ 3` and `α > 0` there are `δ > 0`, `B ≥ 1` and
`c > 0` such that, for `m = ⌊α n⌋₊` uniform random clauses, the hypotheses of `theoremD`
with `t0 = ⌊δ n⌋₊` hold with probability tending to `1`. -/
theorem hypEvent_whp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℕ, 1 ≤ B ∧ ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if HypEvent k ⌊δ * n⌋₊ B c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨p1, -, -, -, -, -, -, p8⟩ := fixed_params hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : 0 < k := by omega
  have hkr : (0 : ℝ) < k := by linarith
  set β := betaK k with hβdef
  have hβ1 : 1 ≤ β := p1.le
  have hβk : β + 5 / 4 ≤ k := by rw [hβdef, betaK]; linarith
  set κ := rhoK - 1 / β with hκdef
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hκ1 : κ ≤ 1 := by
    rw [hκdef, rhoK]
    have : 0 ≤ 1 / β := by positivity
    linarith
  set A := expA α β k with hAdef
  have hA1 : 1 ≤ A := one_le_expA hα.le hβ1 k
  set δ := expDelta α β k with hδdef
  have hδ0 : 0 < δ := by rw [hδdef, expDelta]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, expDelta, div_le_one (by positivity)]
    have : 1 ≤ A ^ 4 := one_le_pow₀ hA1
    nlinarith
  set ε0 := κ * δ / 4 with hε0def
  have hε0 : 0 < ε0 := by positivity
  have hε1 : ε0 ≤ 1 := by
    rw [hε0def, div_le_one (by norm_num)]
    nlinarith
  set R := RK k with hRdef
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
  have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0 : ℝ) < B := by linarith
  set c := κ * δ / (6 * B) with hcdef
  have hc0 : 0 < c := by positivity
  refine ⟨δ, hδ0, B, hB1, c, hc0, ?_⟩
  -- the bound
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
  -- eventually
  set N : ℕ := k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ + ⌈4 / δ⌉₊ + ⌈1 / c⌉₊ + ⌈(4 * k) / δ⌉₊ with hNdef
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (N : ℝ) = k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ + ⌈4 / δ⌉₊ + ⌈1 / c⌉₊ +
      ⌈(4 * k) / δ⌉₊ := by rw [hNdef]; push_cast; ring
  have c1 := Nat.le_ceil (((d0 : ℝ) + 1) / x)
  have c2 := Nat.le_ceil (4 / δ)
  have c3 := Nat.le_ceil (1 / c)
  have c4 := Nat.le_ceil ((4 * k) / δ)
  have z1 : (0 : ℝ) ≤ ⌈((d0 : ℝ) + 1) / x⌉₊ := Nat.cast_nonneg _
  have z2 : (0 : ℝ) ≤ ⌈4 / δ⌉₊ := Nat.cast_nonneg _
  have z3 : (0 : ℝ) ≤ ⌈1 / c⌉₊ := Nat.cast_nonneg _
  have z4 : (0 : ℝ) ≤ ⌈(4 * k) / δ⌉₊ := Nat.cast_nonneg _
  have hkn : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hxn : (d0 : ℝ) + 1 ≤ x * n := by
    have : ((d0 : ℝ) + 1) / x ≤ n := by linarith
    rw [div_le_iff₀ hx0] at this; linarith
  have hδn : 4 ≤ δ * n := by
    have : 4 / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ0] at this; linarith
  have hcn : 1 ≤ c * n := by
    have : 1 / c ≤ n := by linarith
    rw [div_le_iff₀ hc0] at this; linarith
  have hδk : 4 * k ≤ δ * n := by
    have : (4 * k) / δ ≤ n := by linarith
    rw [div_le_iff₀ hδ0] at this; linarith
  set m := ⌊α * n⌋₊ with hmdef
  have hm : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  set t0 := ⌊δ * n⌋₊ with ht0def
  have ht0le : (t0 : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have ht0ge : δ * n - 1 < t0 := by have := Nat.lt_floor_add_one (δ * n); linarith
  -- pointwise
  have hpt : ∀ w : Fin m → Vendor.Clause n k,
      (if HypEvent k t0 B c w then (0:ℝ) else 1) ≤
        (if ExpFail β t0 w then (1:ℝ) else 0) +
          (if x * n < heavyInc w d0 then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : ExpFail β t0 w
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    by_cases h2 : x * n < heavyInc w d0
    · rw [ite_eq_left h2]; split_ifs <;> norm_num
    rw [ite_eq_right h1, ite_eq_right h2]
    suffices hH : HypEvent k t0 B c w by rw [ite_eq_left hH]; norm_num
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
    have hθ : c * n ≤ (κ * t0 - (Bad (formulaOf w) (degW w) d0 R).card) / (3 * B) := by
      rw [le_div_iff₀ (by positivity), hcdef]
      have e1 : κ * (δ * n - 1) ≤ κ * t0 := mul_le_mul_of_nonneg_left ht0ge.le hκ0.le
      have e2 : κ * 4 ≤ κ * (δ * n) := mul_le_mul_of_nonneg_left hδn hκ0.le
      have e3 : κ * δ / (6 * B) * n * (3 * B) = κ * (δ * n) / 2 := by field_simp; ring
      rw [e3]
      rw [hε0def] at hbad'
      linarith
    refine ⟨?_, hB1, formulaOf_expansion (idxExp_of_not_expFail h1), Bad (formulaOf w) (degW w)
      d0 R, fun C hC hCB => ball_card_le_of_not_bad (formulaOf w) (degW w) d0 k R
        (formulaOf_deg_le w) hF hkd C hC hCB, hθ, hcn.trans hθ⟩
    have : ((k : ℝ) * rhoK - 1) / (1 - rhoK) = 4 * k - 5 := by
      rw [rhoK]; field_simp; ring
    rw [this]
    linarith
  calc Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        if HypEvent k t0 B c w then (0:ℝ) else 1)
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

open Classical in
/-- **Main theorem.** For every `k ≥ 3` and `α > 0` there is `c > 0` such that, with
probability tending to `1`, a random `k`-CNF with `⌊α n⌋₊` clauses has the property that
every OBDD(∧) refutation, in every variable order, has a line whose width at some cut is
at least `2^r` with `r > c n`. -/
theorem random_kcnf_obdd_lb (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if WideEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨δ, -, B, -, c, hc, hT⟩ := hypEvent_whp k hk α hα
  refine ⟨c, hc, squeeze_zero' (Eventually.of_forall fun n =>
    Vendor.favg_nonneg fun w => by split_ifs <;> norm_num) (Eventually.of_forall fun n => ?_) hT⟩
  apply Vendor.favg_mono
  intro w
  by_cases hH : HypEvent k ⌊δ * n⌋₊ B c w
  · rw [ite_eq_left (hH.wide hk), ite_eq_left hH]
  · rw [ite_eq_right hH]; split_ifs <;> norm_num

end ObddLB
