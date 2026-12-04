/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Degree

/-!
# Event 2: the analytic bound and the choice of `d0`

* `meet_bound_exp`: `C(n,s) C(m,j) (sk/n)^j ≤ exp(x n (2 log a/D + log r/k))` for
  `x n/D ≤ s ≤ 2 x n/D`, `j ≥ x n/k`, `m ≤ α n`, where `a = eD/x ≥ 1` and
  `r = 2eαk²/D ∈ (0,1]`.
* `exists_d0`: for `x = ε0/B(d0)` with `B(d0) = Bnd k d0 R = (2R+1)(k d0)^{2R}`, some
  explicit `d0` makes the exponent `≤ −1/(4k)`.
* `heavy_prob_le`: then `P(heavyInc w d0 > x n) ≤ exp(−x n/(4k))` once `x n ≥ d0+1`.
-/

open Finset

namespace ObddLB

variable {n k m : ℕ}

lemma meet_bound_exp {α x D : ℝ} (hα : 0 < α) (hx : 0 < x) (hD : 0 < D) (hk : 0 < k)
    (hn : 0 < n) {s j : ℕ} (hm : (m : ℝ) ≤ α * n) (hs1 : x * n / D ≤ s)
    (hs2 : (s : ℝ) ≤ 2 * x * n / D) (hj : x * n / k ≤ j)
    (ha : 1 ≤ Real.exp 1 * D / x) (hr1 : 2 * Real.exp 1 * α * k ^ 2 / D ≤ 1) :
    (n.choose s : ℝ) * (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j ≤
      Real.exp (x * n * (2 * Real.log (Real.exp 1 * D / x) / D +
        Real.log (2 * Real.exp 1 * α * k ^ 2 / D) / k)) := by
  set a := Real.exp 1 * D / x with hadef
  set r := 2 * Real.exp 1 * α * k ^ 2 / D with hrdef
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hxn : 0 < x * n / D := by positivity
  have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hxn hs1
  have hj0 : (0 : ℝ) < j := lt_of_lt_of_le (by positivity) hj
  have hr0 : 0 < r := by positivity
  -- the `s` factor
  have hS : (n.choose s : ℝ) ≤ a ^ s := by
    have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / s.factorial := Nat.choose_le_pow_div s n
    have h2 : (n : ℝ) ^ s / s.factorial = ((n : ℝ) / s) ^ s * ((s : ℝ) ^ s / s.factorial) := by
      rw [div_pow]; field_simp
    have h3 : (s : ℝ) ^ s / s.factorial ≤ Real.exp 1 ^ s := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp _ hs0.le _
    have h4 : Real.exp 1 * n / s ≤ a := by
      rw [hadef, div_le_div_iff₀ hs0 hx]
      rw [div_le_iff₀ hD] at hs1
      nlinarith
    calc (n.choose s : ℝ) ≤ ((n : ℝ) / s) ^ s * Real.exp 1 ^ s := by
          refine h1.trans ?_
          rw [h2]; gcongr
      _ = (Real.exp 1 * n / s) ^ s := by rw [← mul_pow]; ring
      _ ≤ a ^ s := pow_le_pow_left₀ (by positivity) h4 _
  -- the `j` factor
  have hJ : (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j ≤ r ^ j := by
    have h1 : (m.choose j : ℝ) ≤ (m : ℝ) ^ j / j.factorial := Nat.choose_le_pow_div j m
    have h2 : (m : ℝ) ^ j / j.factorial * ((s : ℝ) * k / n) ^ j =
        ((m : ℝ) * s * k / (n * j)) ^ j * ((j : ℝ) ^ j / j.factorial) := by
      simp only [div_pow, mul_pow]; field_simp
    have h3 : (j : ℝ) ^ j / j.factorial ≤ Real.exp 1 ^ j := by
      rw [← Real.exp_nat_mul, mul_one]
      exact Real.pow_div_factorial_le_exp _ hj0.le _
    have h4 : Real.exp 1 * ((m : ℝ) * s * k / (n * j)) ≤ r := by
      rw [hrdef, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hD]
      rw [div_le_iff₀ hk'] at hj
      rw [le_div_iff₀ hD] at hs2
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      have e1 : Real.exp 1 * (m * s * k) * D ≤ Real.exp 1 * (α * n * (2 * x * n)) * k := by
        have : (m : ℝ) * (s * D) ≤ α * n * (2 * x * n) :=
          mul_le_mul hm hs2 (by positivity) (by positivity)
        calc Real.exp 1 * (m * s * k) * D = Real.exp 1 * k * (m * (s * D)) := by ring
          _ ≤ Real.exp 1 * k * (α * n * (2 * x * n)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      have e2 : Real.exp 1 * (α * n * (2 * x * n)) * k ≤ 2 * Real.exp 1 * α * k ^ 2 * (n * j) := by
        have : 2 * Real.exp 1 * α * k * n * (x * n) ≤ 2 * Real.exp 1 * α * k * n * (j * k) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
        calc Real.exp 1 * (α * n * (2 * x * n)) * k = 2 * Real.exp 1 * α * k * n * (x * n) := by
              ring
          _ ≤ 2 * Real.exp 1 * α * k * n * (j * k) := this
          _ = _ := by ring
      linarith
    calc (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j
        ≤ (m : ℝ) ^ j / j.factorial * ((s : ℝ) * k / n) ^ j :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((m : ℝ) * s * k / (n * j)) ^ j * Real.exp 1 ^ j := by
          rw [h2]; gcongr
      _ = (Real.exp 1 * ((m : ℝ) * s * k / (n * j))) ^ j := by rw [mul_pow]; ring
      _ ≤ r ^ j := pow_le_pow_left₀ (by positivity) h4 _
  -- exponentials
  have ha0 : 0 < a := by linarith
  have hla : 0 ≤ Real.log a := Real.log_nonneg ha
  have hlr : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  have hEa : a ^ s ≤ Real.exp (2 * x * n / D * Real.log a) := by
    rw [← Real.exp_log ha0, ← Real.exp_nat_mul, Real.log_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs2 hla)
  have hEr : r ^ j ≤ Real.exp (x * n / k * Real.log r) := by
    rw [← Real.exp_log hr0, ← Real.exp_nat_mul, Real.log_exp]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hj hlr)
  calc (n.choose s : ℝ) * (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j
      = (n.choose s : ℝ) * ((m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j) := by ring
    _ ≤ a ^ s * r ^ j := mul_le_mul hS hJ (by positivity) (by positivity)
    _ ≤ Real.exp (2 * x * n / D * Real.log a) * Real.exp (x * n / k * Real.log r) :=
        mul_le_mul hEa hEr (by positivity) (by positivity)
    _ = _ := by
        rw [← Real.exp_add]
        congr 1
        field_simp

/-- The explicit degree threshold. -/
noncomputable def d0Of (k R : ℕ) (α ε0 : ℝ) : ℕ :=
  ⌈(2 * Real.exp 1 * α * k ^ 2) ^ 2 +
    16 * k * (1 + Real.log (2 * R + 1) + 2 * R * Real.log k - Real.log ε0) +
    16 * k * (2 * R + 1) + Real.exp 1⌉₊ + 1

lemma d0Of_spec (k R : ℕ) (hk : 1 ≤ k) {α ε0 : ℝ} (hα : 0 < α) (hε0 : 0 < ε0)
    (hε1 : ε0 ≤ 1) {d0 : ℕ} (hd0 : d0 = d0Of k R α ε0) {D x : ℝ} (hD : D = d0 + 1)
    (hx : x = ε0 / Bnd k d0 R) :
    1 ≤ d0 ∧ 0 < x ∧ x ≤ 1 ∧ 2 ≤ D ∧ 1 ≤ Real.exp 1 * D / x ∧
      2 * Real.exp 1 * α * k ^ 2 / D ≤ 1 ∧
      2 * Real.log (Real.exp 1 * D / x) / D +
        Real.log (2 * Real.exp 1 * α * k ^ 2 / D) / k ≤ -1 / (4 * k) := by
  set y := 2 * Real.exp 1 * α * (k : ℝ) ^ 2 with hydef
  set c2 := 1 + Real.log (2 * R + 1) + 2 * R * Real.log k - Real.log ε0 with hc2def
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hy0 : 0 < y := by positivity
  have hc2 : 0 ≤ c2 := by
    have hR : (0:ℝ) ≤ R := by positivity
    have h1 : 0 ≤ Real.log (2 * R + 1) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ Real.log k := Real.log_nonneg hk'
    have h3 : Real.log ε0 ≤ 0 := Real.log_nonpos hε0.le hε1
    have : (0 : ℝ) ≤ 2 * R * Real.log k := by positivity
    linarith
  have hceil : y ^ 2 + 16 * k * c2 + 16 * k * (2 * R + 1) + Real.exp 1 ≤
      (⌈y ^ 2 + 16 * k * c2 + 16 * k * (2 * R + 1) + Real.exp 1⌉₊ : ℝ) := Nat.le_ceil _
  have hDeq : D = (⌈y ^ 2 + 16 * k * c2 + 16 * k * (2 * R + 1) + Real.exp 1⌉₊ : ℝ) + 2 := by
    rw [hD, hd0, d0Of]; push_cast; ring
  have hR0 : (0 : ℝ) ≤ R := by positivity
  have hkc : 0 ≤ 16 * (k : ℝ) * c2 := by positivity
  have hkR : 0 ≤ 16 * (k : ℝ) * (2 * R + 1) := by positivity
  have hDy : y ^ 2 + 2 ≤ D := by rw [hDeq]; linarith [Real.exp_pos 1]
  have hDc : 16 * k * c2 ≤ D := by rw [hDeq]; nlinarith [Real.exp_pos 1, sq_nonneg y]
  have hDR : 16 * k * (2 * R + 1) ≤ D := by rw [hDeq]; nlinarith [Real.exp_pos 1, sq_nonneg y]
  have hDe : Real.exp 1 ≤ D := by rw [hDeq]; nlinarith [sq_nonneg y]
  have hD2 : 2 ≤ D := by nlinarith [sq_nonneg y]
  have hDpos : 0 < D := by linarith
  have hd01 : 1 ≤ d0 := by rw [hd0, d0Of]; exact Nat.le_add_left _ _
  have hkd : 1 ≤ k * d0 := Nat.mul_le_mul hk hd01
  set B : ℝ := (Bnd k d0 R : ℝ) with hBdef
  have hBeq : B = (2 * R + 1) * ((k : ℝ) * d0) ^ (2 * R) := by rw [hBdef, Bnd]; push_cast; ring
  have hkd' : (1 : ℝ) ≤ (k : ℝ) * d0 := by exact_mod_cast hkd
  have hB1 : 1 ≤ B := by
    rw [hBeq]
    have : 1 ≤ ((k : ℝ) * d0) ^ (2 * R) := one_le_pow₀ hkd'
    nlinarith
  have hBpos : 0 < B := by linarith
  have hxpos : 0 < x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hBpos]; linarith
  have haeq : Real.exp 1 * D / x = Real.exp 1 * D * B / ε0 := by
    rw [hx]; field_simp
  have ha : 1 ≤ Real.exp 1 * D / x := by
    rw [haeq, le_div_iff₀ hε0]
    have h1 : 1 ≤ Real.exp 1 * D := by
      calc (1:ℝ) = 1 * 1 := by norm_num
        _ ≤ Real.exp 1 * D := mul_le_mul he1 (by linarith) (by norm_num) (by linarith)
    calc 1 * ε0 ≤ 1 * 1 := by linarith
      _ ≤ Real.exp 1 * D * B := mul_le_mul h1 hB1 (by norm_num) (by linarith)
  have hr : y / D ≤ 1 := by
    rw [div_le_one hDpos]; linarith [sq_nonneg (y - 1), hy0, hDy]
  set L := Real.log D with hLdef
  have hL1 : 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 1) hDe
    rwa [Real.log_exp] at this
  have hd0D : (d0 : ℝ) ≤ D := by rw [hD]; linarith
  have hd0pos : (0 : ℝ) < d0 := by exact_mod_cast hd01
  have hloga : Real.log (Real.exp 1 * D / x) ≤ c2 + (2 * R + 1) * L := by
    rw [haeq, Real.log_div (by positivity) hε0.ne', Real.log_mul (by positivity) hBpos.ne',
      Real.log_mul (by positivity) hDpos.ne', Real.log_exp, hBeq,
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) hd0pos.ne']
    have h1 : Real.log d0 ≤ L := Real.log_le_log hd0pos hd0D
    have : (2 * R : ℕ) = (2 * (R : ℝ)) := by push_cast; ring
    rw [this, hc2def]
    have h2 : 2 * (R : ℝ) * Real.log d0 ≤ 2 * R * L :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  have hlogr : Real.log (y / D) ≤ -(L / 2) := by
    rw [Real.log_div hy0.ne' hDpos.ne']
    have h1 : Real.log (y ^ 2) ≤ L := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  refine ⟨hd01, hxpos, hx1, hD2, ha, hr, ?_⟩
  have hkpos : (0 : ℝ) < k := by linarith
  have e1 : 2 * Real.log (Real.exp 1 * D / x) / D ≤ L / (4 * k) := by
    rw [div_le_div_iff₀ hDpos (by positivity)]
    have : 2 * Real.log (Real.exp 1 * D / x) ≤ 2 * (c2 + (2 * R + 1) * L) := by linarith
    have hA : 2 * Real.log (Real.exp 1 * D / x) * (4 * k) ≤
        2 * (c2 + (2 * R + 1) * L) * (4 * k) := mul_le_mul_of_nonneg_right this (by positivity)
    have hLD : D ≤ L * D := le_mul_of_one_le_left hDpos.le hL1
    have hRL : L * (16 * k * (2 * R + 1)) ≤ L * D :=
      mul_le_mul_of_nonneg_left hDR (by linarith)
    linarith
  have e2 : Real.log (y / D) / k ≤ -(L / 2) / k := div_le_div_of_nonneg_right hlogr hkpos.le
  have e3 : L / (4 * k) + -(L / 2) / k = -(L / (4 * k)) := by field_simp; ring
  have e4 : -(L / (4 * k)) ≤ -1 / (4 * k) := by
    rw [neg_div]; apply neg_le_neg; exact div_le_div_of_nonneg_right hL1 (by positivity)
  linarith

open Classical in
/-- **Event 2.** `P(heavyInc w d0 > x n) ≤ exp(−(x/(4k)) n)` under the conclusions of
`d0Of_spec` and `x n ≥ d0 + 1`. -/
theorem heavy_prob_le (hk : 0 < k) (hkn : k ≤ n) (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (hm : (m : ℝ) ≤ α * n) (d0 : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hD2 : (2 : ℝ) ≤ d0 + 1) (ha : 1 ≤ Real.exp 1 * (d0 + 1) / x)
    (hr1 : 2 * Real.exp 1 * α * k ^ 2 / (d0 + 1) ≤ 1)
    (hγ : 2 * Real.log (Real.exp 1 * (d0 + 1) / x) / (d0 + 1) +
        Real.log (2 * Real.exp 1 * α * k ^ 2 / (d0 + 1)) / k ≤ -1 / (4 * k))
    (hxn : (d0 : ℝ) + 1 ≤ x * n) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
      if x * n < heavyInc w d0 then (1:ℝ) else 0) ≤ Real.exp (-(x / (4 * k)) * n) := by
  set D : ℝ := d0 + 1 with hDdef
  have hDpos : 0 < D := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set s := ⌈x * n / D⌉₊ with hsdef
  have hs1 : x * n / D ≤ s := Nat.le_ceil _
  have hxnD : 1 ≤ x * n / D := by rw [le_div_iff₀ hDpos]; linarith
  have hs2 : (s : ℝ) ≤ 2 * x * n / D := by
    have := Nat.ceil_lt_add_one (show 0 ≤ x * n / D by positivity)
    have h2 : 2 * x * n / D = x * n / D + x * n / D := by ring
    rw [h2]; linarith
  have hsn : s ≤ n := by
    have : (s : ℝ) ≤ n := by
      refine hs2.trans ?_
      rw [div_le_iff₀ hDpos]
      nlinarith
    exact_mod_cast this
  have hpt : ∀ w : Fin m → Vendor.Clause n k, (if x * n < heavyInc w d0 then (1:ℝ) else 0) ≤
      (if MeetEvent s ⌈x * n / k⌉₊ w then (1:ℝ) else 0) := by
    intro w
    by_cases h : x * n < heavyInc w d0
    · rw [ite_eq_left h, ite_eq_left (meetEvent_of_heavyInc hk w d0 x s hsn hs1 h)]
    · rw [ite_eq_right h]; split_ifs <;> norm_num
  refine (Vendor.favg_mono hpt).trans ((meetEvent_prob_le hkn hn s _).trans ?_)
  refine (meet_bound_exp hα hx hDpos hk hn hm hs1 hs2 (Nat.le_ceil _) ha hr1).trans ?_
  apply Real.exp_le_exp.mpr
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : x * n * (2 * Real.log (Real.exp 1 * D / x) / D +
      Real.log (2 * Real.exp 1 * α * k ^ 2 / D) / k) ≤ x * n * (-1 / (4 * k)) :=
    mul_le_mul_of_nonneg_left hγ (by positivity)
  calc _ ≤ x * n * (-1 / (4 * k)) := this
    _ = -(x / (4 * k)) * n := by ring

end ObddLB
