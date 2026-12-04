/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Compile

/-!
# Expansion at a general rate (paper Remark `rem:compile`)

Paper Lemma `lem:exp` is formalized in `Random/Expansion.lean` for rates `β ≤ k − 5/4`. Here
the rate is any `β ≥ 1` with `β < k − 1`: the hypothesis is an integer `q ≥ 1` with
`q (k − 1 − β) ≥ 1`, written `q (β + 1) + 1 ≤ q k`. The first-moment bound
`expFail_prob_le_sum` is already general; only the per-term estimate and the sum change.

* `exp_term_le_gen`: the term for `t` clauses is at most `2^q (A^q β / n) · t 2^{-t}` when
  `A^q β t / n ≤ 2^{-q}`. (With `c = k t − ⌊β t⌋ − t ≥ t / q`: the term is at most
  `A^t (β t / n)^c ≤ (A^q β t / n)^c`.)
* `expDeltaQ α β k q = 1 / (2^q A^q β)`: the expansion scale. For `q = 4` it is `expDelta`.
* `expFail_prob_le_gen`: expansion at rate `β` of all sets of at most `δ n` clause positions
  fails with probability at most `2^{q+1} A^q β / n`.
* `genEvent_whp`: for every such `β`, every radius `R` and every `0 < ε₀ ≤ 1` there is `B ≥ 1`
  with `P(GenEvent β ⌊δ n⌋₊ B R ε₀) → 1` (the general-rate form of `ballEvent_whp`).

The paper's Remark `rem:compile` uses `A^{1/κ}` with `κ = k − 1 − β`; here `1/κ` is rounded up
to the integer `q`, which changes constants only.
-/

open Finset Filter

namespace ObddLB

variable {n k m : ℕ}

/-- The per-`t` bound at a general rate. -/
lemma exp_term_le_gen {α β : ℝ} (hα : 0 ≤ α) (hβ1 : 1 ≤ β) (q : ℕ) (hq : 1 ≤ q)
    (hβq : (q : ℝ) * (β + 1) + 1 ≤ q * k)
    {n m t : ℕ} (hn : 0 < n) (hm : (m : ℝ) ≤ α * n) (ht : 1 ≤ t)
    (hy : expA α β k ^ q * β * t / n ≤ (1 / 2) ^ q) :
    (n.choose ⌊β * t⌋₊ : ℝ) * (m.choose t : ℝ) * (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) ≤
      2 ^ q * (expA α β k ^ q * β / n) * (t * (1 / 2) ^ t) := by
  set A := expA α β k with hAdef
  have hA1 : 1 ≤ A := one_le_expA hα hβ1 k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set v := ⌊β * t⌋₊ with hvdef
  have hv : (v : ℝ) ≤ β * t := Nat.floor_le (by positivity)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hκ1 : β + 1 ≤ k := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon (by linarith : (0 : ℝ) < q)
    linarith
  have hvt : v + t ≤ k * t := by
    have : (v : ℝ) + t ≤ (k : ℝ) * t := by nlinarith
    exact_mod_cast this
  set c := k * t - v - t with hcdef
  have hc : v + t + c = k * t := by omega
  have hcr : (c : ℝ) = k * t - v - t := by
    have : ((v + t + c : ℕ) : ℝ) = ((k * t : ℕ) : ℝ) := by rw [hc]
    push_cast at this
    linarith
  have hqc : t ≤ q * c := by
    have h1 : (t : ℝ) * (q * (β + 1) + 1) ≤ t * (q * k) :=
      mul_le_mul_of_nonneg_left hβq (by positivity)
    have h2 : (q : ℝ) * v ≤ q * (β * t) := mul_le_mul_of_nonneg_left hv (by positivity)
    have : (t : ℝ) ≤ q * c := by rw [hcr]; nlinarith
    exact_mod_cast this
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · rw [h0] at hqc; omega
    · exact h0
  set x := β * t / n with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hvx : (v : ℝ) / n ≤ x := div_le_div_of_nonneg_right hv hn'.le
  have hv0 : (0 : ℝ) ≤ (v : ℝ) / n := by positivity
  -- step A
  have hA : (m.choose t : ℝ) ≤ (α * n) ^ t / t.factorial :=
    (Nat.choose_le_pow_div t m).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hm _) (by positivity))
  -- step B
  have hB : (n.choose v : ℝ) * ((v : ℝ) / n) ^ v ≤ Real.exp v := by
    calc (n.choose v : ℝ) * ((v : ℝ) / n) ^ v ≤ ((n : ℝ) ^ v / v.factorial) * ((v : ℝ) / n) ^ v :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div v n) (by positivity)
      _ = (v : ℝ) ^ v / v.factorial := by
          rw [div_pow]
          field_simp
      _ ≤ Real.exp v := Real.pow_div_factorial_le_exp _ (by positivity) _
  -- step C
  have hC : (α * n) ^ t / t.factorial * x ^ t ≤ (α * β) ^ t * Real.exp t := by
    have : (α * n) ^ t / t.factorial * x ^ t = (α * β) ^ t * ((t : ℝ) ^ t / t.factorial) := by
      rw [hxdef, div_pow, mul_pow, mul_pow, mul_pow]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) _)
      (by positivity)
  have hsplit : ((v : ℝ) / n) ^ (k * t) = ((v : ℝ) / n) ^ v * ((v : ℝ) / n) ^ t *
      ((v : ℝ) / n) ^ c := by
    rw [← hc, pow_add, pow_add]
  have hexpv : Real.exp v ≤ Real.exp k ^ t := by
    rw [← Real.exp_nat_mul, mul_comm]
    apply Real.exp_le_exp.mpr
    have : (v : ℝ) ≤ (k * t : ℕ) := by exact_mod_cast (by omega : v ≤ k * t)
    push_cast at this
    exact this
  have hexpt : Real.exp t = Real.exp 1 ^ t := by
    rw [← Real.exp_nat_mul, mul_one]
  have hstep1 : (n.choose v : ℝ) * (m.choose t : ℝ) * ((v : ℝ) / n) ^ (k * t) ≤
      A ^ t * x ^ c := by
    rw [hsplit]
    have e1 : (n.choose v : ℝ) * (m.choose t : ℝ) * (((v : ℝ) / n) ^ v * ((v : ℝ) / n) ^ t *
        ((v : ℝ) / n) ^ c) = ((n.choose v : ℝ) * ((v : ℝ) / n) ^ v) *
        ((m.choose t : ℝ) * ((v : ℝ) / n) ^ t) * ((v : ℝ) / n) ^ c := by ring
    rw [e1]
    have h2 : (m.choose t : ℝ) * ((v : ℝ) / n) ^ t ≤ (α * β) ^ t * Real.exp t :=
      (mul_le_mul hA (pow_le_pow_left₀ hv0 hvx _) (by positivity) (by positivity)).trans hC
    have h3 : ((v : ℝ) / n) ^ c ≤ x ^ c := pow_le_pow_left₀ hv0 hvx _
    calc ((n.choose v : ℝ) * ((v : ℝ) / n) ^ v) * ((m.choose t : ℝ) * ((v : ℝ) / n) ^ t) *
          ((v : ℝ) / n) ^ c ≤ Real.exp k ^ t * ((α * β) ^ t * Real.exp 1 ^ t) * x ^ c := by
          rw [← hexpt]
          gcongr
          exact hB.trans hexpv
      _ = (α * β * Real.exp k * Real.exp 1) ^ t * x ^ c := by ring
      _ ≤ A ^ t * x ^ c := by
          gcongr
          rw [hAdef, expA, Real.exp_add]
          have : 0 ≤ β * Real.exp k * Real.exp 1 := by positivity
          nlinarith
  have hstep2 : A ^ t * x ^ c ≤ (A ^ q * x) ^ c := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 hqc) (by positivity)
  set y := A ^ q * x with hydef
  have hy0 : 0 ≤ y := by positivity
  have hy' : y ≤ (1 / 2) ^ q := by
    rw [hydef, hxdef]
    calc A ^ q * (β * t / n) = A ^ q * β * t / n := by ring
      _ ≤ (1 / 2) ^ q := hy
  have hstep3 : y ^ c ≤ 2 ^ q * y * (1 / 2) ^ t := by
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [hc'] at hqc ⊢
    have h1 : y ^ c' ≤ ((1 / 2 : ℝ) ^ q) ^ c' := pow_le_pow_left₀ hy0 hy' _
    have h22 : (2 : ℝ) ^ q * (1 / 2) ^ q = 1 := by rw [← mul_pow]; norm_num
    have h2 : ((1 / 2 : ℝ) ^ q) ^ c' = 2 ^ q * (1 / 2) ^ (q * (c' + 1)) := by
      rw [← pow_mul, mul_add, mul_one, pow_add]
      linear_combination (-(1 / 2 : ℝ) ^ (q * c')) * h22
    have h3 : ((1 : ℝ) / 2) ^ (q * (c' + 1)) ≤ (1 / 2) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hqc
    have h4 : y ^ c' ≤ 2 ^ q * (1 / 2) ^ t := by
      rw [h2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    calc y ^ (c' + 1) = y * y ^ c' := by ring
      _ ≤ y * (2 ^ q * (1 / 2) ^ t) := mul_le_mul_of_nonneg_left h4 hy0
      _ = 2 ^ q * y * (1 / 2) ^ t := by ring
  calc _ ≤ A ^ t * x ^ c := hstep1
    _ ≤ y ^ c := hstep2
    _ ≤ 2 ^ q * y * (1 / 2) ^ t := hstep3
    _ = 2 ^ q * (A ^ q * β / n) * (t * (1 / 2) ^ t) := by
        rw [hydef, hxdef]; ring

/-- The expansion scale at a general rate, `δ = 1/(2^q A^q β)`. -/
noncomputable def expDeltaQ (α β : ℝ) (k q : ℕ) : ℝ := 1 / (2 ^ q * expA α β k ^ q * β)

lemma expDeltaQ_pos_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (k q : ℕ) :
    0 < expDeltaQ α β k q ∧ expDeltaQ α β k q ≤ 1 := by
  have hA1 : 1 ≤ expA α β k := one_le_expA hα hβ k
  have hAq : 1 ≤ expA α β k ^ q := one_le_pow₀ hA1
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hpos : 0 < 2 ^ q * expA α β k ^ q * β :=
    mul_pos (mul_pos (by positivity) (pow_pos (by linarith) q)) hβ0
  refine ⟨by rw [expDeltaQ]; exact div_pos one_pos hpos, ?_⟩
  rw [expDeltaQ, div_le_one hpos]
  have : 1 ≤ 2 ^ q * expA α β k ^ q := by nlinarith
  nlinarith

open Classical in
/-- **Expansion at a general rate.** For `n ≥ k`, `n ≥ 1`, `m ≤ αn` and `t0 ≤ δ n`, expansion
at rate `β` fails with probability at most `2^{q+1} A^q β / n`. -/
theorem expFail_prob_le_gen {α β : ℝ} (hα : 0 ≤ α) (hβ1 : 1 ≤ β) (q : ℕ) (hq : 1 ≤ q)
    (hβq : (q : ℝ) * (β + 1) + 1 ≤ q * k)
    (hkn : k ≤ n) (hn : 0 < n) (hm : (m : ℝ) ≤ α * n) (t0 : ℕ)
    (ht0 : (t0 : ℝ) ≤ expDeltaQ α β k q * n) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) ≤
      2 ^ (q + 1) * expA α β k ^ q * β / n := by
  set A := expA α β k
  have hA1 : 1 ≤ A := one_le_expA hα hβ1 k
  have hAq : 1 ≤ A ^ q := one_le_pow₀ hA1
  have h2q : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
  have hβ0 : 0 < β := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < 2 ^ q * A ^ q * β := mul_pos (mul_pos (by positivity) (by linarith)) hβ0
  have hD : expDeltaQ α β k q * (2 ^ q * A ^ q * β) = 1 := by
    unfold expDeltaQ
    exact div_mul_cancel₀ _ hpos.ne'
  have hv : ⌊β * t0⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    have h1 : β * expDeltaQ α β k q ≤ 1 := by
      have e : β * expDeltaQ α β k q * (2 ^ q * A ^ q) = 1 := by rw [← hD]; ring
      have h16 : 1 ≤ 2 ^ q * A ^ q := by nlinarith
      have hnn : 0 ≤ β * expDeltaQ α β k q :=
        mul_nonneg hβ0.le (expDeltaQ_pos_le_one hα hβ1 k q).1.le
      nlinarith
    calc β * t0 ≤ β * (expDeltaQ α β k q * n) := mul_le_mul_of_nonneg_left ht0 (by linarith)
      _ = β * expDeltaQ α β k q * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right h1 hn'.le
      _ = n := one_mul _
  refine (expFail_prob_le_sum (by linarith) hkn t0 hv).trans ?_
  calc _ ≤ ∑ t ∈ Icc 1 t0, 2 ^ q * (A ^ q * β / n) * (t * (1 / 2) ^ t) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht1, htt⟩ := mem_Icc.mp ht
        apply exp_term_le_gen hα hβ1 q hq hβq hn hm ht1
        have htr : (t : ℝ) ≤ expDeltaQ α β k q * n :=
          le_trans (by exact_mod_cast htt) ht0
        rw [div_le_iff₀ hn']
        have h22 : (2 : ℝ) ^ q * (1 / 2) ^ q = 1 := by rw [← mul_pow]; norm_num
        have hstep : A ^ q * β * t ≤ A ^ q * β * (expDeltaQ α β k q * n) :=
          mul_le_mul_of_nonneg_left htr (by positivity)
        have e : A ^ q * β * (expDeltaQ α β k q * n) = (1 / 2) ^ q * n := by
          have e1 : A ^ q * β * (expDeltaQ α β k q * n) * 2 ^ q = n := by
            linear_combination (n : ℝ) * hD
          have e2 : (1 / 2 : ℝ) ^ q * n * 2 ^ q = n := by
            linear_combination (n : ℝ) * h22
          exact mul_right_cancel₀ (by positivity : (2 : ℝ) ^ q ≠ 0) (e1.trans e2.symm)
        linarith
    _ = 2 ^ q * (A ^ q * β / n) * ∑ t ∈ Icc 1 t0, (t : ℝ) * (1 / 2) ^ t := by
        rw [mul_sum]
    _ ≤ 2 ^ q * (A ^ q * β / n) * 2 :=
        mul_le_mul_of_nonneg_left (sum_mul_half_pow_le _) (by positivity)
    _ = 2 ^ (q + 1) * A ^ q * β / n := by ring

open Classical in
/-- **The probabilistic inputs at a general rate.** -/
theorem genEvent_whp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ1 : 1 ≤ β)
    (q : ℕ) (hq : 1 ≤ q) (hβq : (q : ℝ) * (β + 1) + 1 ≤ q * k) (R : ℕ) (ε0 : ℝ)
    (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) :
    ∃ B : ℕ, 1 ≤ B ∧
      Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if GenEvent β ⌊expDeltaQ α β k q * n⌋₊ B R ε0 w then (0:ℝ) else 1))
        atTop (nhds 0) := by
  have hkpos : 0 < k := by omega
  set A := expA α β k with hAdef
  set δ := expDeltaQ α β k q with hδdef
  have hδ0 : 0 < δ := (expDeltaQ_pos_le_one hα.le hβ1 k q).1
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
  have hg : Tendsto (fun n : ℕ => 2 ^ (q + 1) * A ^ q * β / (n : ℝ) + Real.exp (-(x / (4 * k)) * n))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 ^ (q + 1) * A ^ q * β / (n : ℝ)) atTop (nhds 0) :=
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
      (if GenEvent β t0 B R ε0 w then (0:ℝ) else 1) ≤
        (if ExpFail β t0 w then (1:ℝ) else 0) +
          (if x * n < heavyInc w d0 then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : ExpFail β t0 w
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    by_cases h2 : x * n < heavyInc w d0
    · rw [ite_eq_left h2]; split_ifs <;> norm_num
    rw [ite_eq_right h1, ite_eq_right h2]
    suffices hH : GenEvent β t0 B R ε0 w by rw [ite_eq_left hH]; norm_num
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
        if GenEvent β t0 B R ε0 w then (0:ℝ) else 1)
      ≤ Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
          (if ExpFail β t0 w then (1:ℝ) else 0) +
            (if x * n < heavyInc w d0 then (1:ℝ) else 0)) := Vendor.favg_mono hpt
    _ = Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) +
          Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
            if x * n < heavyInc w d0 then (1:ℝ) else 0) := Vendor.favg_add _ _
    _ ≤ 2 ^ (q + 1) * A ^ q * β / n + Real.exp (-(x / (4 * k)) * n) := by
        gcongr
        · exact expFail_prob_le_gen hα.le hβ1 q hq hβq hkn hn0 hm t0 ht0le
        · exact heavy_prob_le hkpos hkn hn0 hα hm d0 hx0 hx1 hD2 ha hr1 hγ hxn


end ObddLB
