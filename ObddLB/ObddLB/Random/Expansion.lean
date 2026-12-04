/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Formula
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Event 1: expansion of small subfamilies (first moment)

`ExpFail β t0 w`: some set `I` of at most `t0` clause indices spans fewer than `β|I|`
variables. With `1 ≤ β ≤ k − 5/4`, `m ≤ αn`, `A = (α+1)β e^{k+1}`, `δ = 1/(16 A⁴ β)`
and `t0 = ⌊δ n⌋₊`, the probability of `ExpFail` is at most `32 A⁴ β / n`
(`expFail_prob_le`).

Union bound: a failing `I` with `|I| = t` has its supports inside some `W` with
`|W| = v = ⌊β t⌋₊`, so the failure probability is at most
`Σ_{1 ≤ t ≤ t0} C(m,t) C(n,v) (v/n)^{kt}`. Write `kt = v + t + c`; then `4c ≥ t`,
and each term is at most `A^t (βt/n)^c ≤ (A⁴βt/n)^c ≤ 16 (A⁴β/n) · t 2^{-t}`.
-/

open Finset

namespace ObddLB

variable {n k m : ℕ}

/-- Failure of expansion for index sets of size `≤ t0`. -/
def ExpFail (β : ℝ) (t0 : ℕ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∃ I : Finset (Fin m), I.card ≤ t0 ∧ ((I.biUnion fun i => (w i).1.1).card : ℝ) < β * I.card

lemma idxExp_of_not_expFail {β : ℝ} {t0 : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : ¬ ExpFail β t0 w) : IdxExp β t0 w := by
  intro I hI
  by_contra h'
  exact h ⟨I, hI, not_le.mp h'⟩

/-- The constant `A = (α+1) β e^{k+1}`. -/
noncomputable def expA (α β : ℝ) (k : ℕ) : ℝ := (α + 1) * β * Real.exp (k + 1)

lemma one_le_expA {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (k : ℕ) : 1 ≤ expA α β k := by
  unfold expA
  have h1 : 1 ≤ Real.exp ((k : ℝ) + 1) := Real.one_le_exp (by positivity)
  have h2 : 1 ≤ (α + 1) * β := by nlinarith
  nlinarith

open Classical in
lemma expFail_pointwise {β : ℝ} (hβ : 0 ≤ β) (t0 : ℕ) (hv : ⌊β * t0⌋₊ ≤ n)
    (w : Fin m → Vendor.Clause n k) :
    (if ExpFail β t0 w then (1:ℝ) else 0) ≤
      ∑ t ∈ Icc (1:ℕ) t0, ∑ W ∈ (univ : Finset (Fin n)).powersetCard ⌊β * t⌋₊,
        ∑ I ∈ (univ : Finset (Fin m)).powersetCard t,
          ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) := by
  have hnn : ∀ (W : Finset (Fin n)) (I : Finset (Fin m)),
      0 ≤ ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) := by
    intro W I
    apply prod_nonneg
    intro i _
    split_ifs <;> norm_num
  have hn1 : ∀ (t : ℕ) (W : Finset (Fin n)), 0 ≤ ∑ I ∈ (univ : Finset (Fin m)).powersetCard t,
      ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) :=
    fun t W => sum_nonneg fun I _ => hnn W I
  have hn2 : ∀ t : ℕ, 0 ≤ ∑ W ∈ (univ : Finset (Fin n)).powersetCard ⌊β * t⌋₊,
      ∑ I ∈ (univ : Finset (Fin m)).powersetCard t,
        ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) :=
    fun t => sum_nonneg fun W _ => hn1 t W
  by_cases hf : ExpFail β t0 w
  · rw [ite_eq_left hf]
    obtain ⟨I, hIt, hlt⟩ := hf
    set U := I.biUnion fun i => (w i).1.1
    have ht1 : 1 ≤ I.card := by
      by_contra h0
      have : I.card = 0 := by omega
      rw [this, Nat.cast_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (Nat.cast_nonneg _))
    have hU : U.card ≤ ⌊β * I.card⌋₊ := Nat.le_floor hlt.le
    have hvn : ⌊β * I.card⌋₊ ≤ n := by
      refine le_trans (Nat.floor_le_floor ?_) hv
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hIt) hβ
    obtain ⟨W, hUW, hWc⟩ := exists_superset_card_eq hU (by simpa using hvn)
    have hone : ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) = 1 := by
      apply prod_eq_one
      intro i hi
      rw [ite_eq_left ((subset_biUnion_of_mem (fun i => (w i).1.1) hi).trans hUW)]
    calc (1:ℝ) = ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) := hone.symm
      _ ≤ ∑ J ∈ (univ : Finset (Fin m)).powersetCard I.card,
            ∏ i ∈ J, (if (w i).1.1 ⊆ W then (1:ℝ) else 0) :=
          single_le_sum (fun J _ => hnn W J) (by simp)
      _ ≤ ∑ W' ∈ (univ : Finset (Fin n)).powersetCard ⌊β * I.card⌋₊,
            ∑ J ∈ (univ : Finset (Fin m)).powersetCard I.card,
              ∏ i ∈ J, (if (w i).1.1 ⊆ W' then (1:ℝ) else 0) :=
          single_le_sum (f := fun W' => ∑ J ∈ (univ : Finset (Fin m)).powersetCard I.card,
              ∏ i ∈ J, (if (w i).1.1 ⊆ W' then (1:ℝ) else 0))
            (fun W' _ => hn1 _ W') (by simp [hWc])
      _ ≤ _ := single_le_sum (f := fun t : ℕ => ∑ W' ∈ (univ : Finset (Fin n)).powersetCard
              ⌊β * t⌋₊, ∑ J ∈ (univ : Finset (Fin m)).powersetCard t,
              ∏ i ∈ J, (if (w i).1.1 ⊆ W' then (1:ℝ) else 0))
            (fun t _ => hn2 t) (mem_Icc.mpr ⟨ht1, hIt⟩)
  · rw [ite_eq_right hf]
    exact sum_nonneg fun t _ => hn2 t

open Classical in
/-- The first-moment bound. -/
lemma expFail_prob_le_sum {β : ℝ} (hβ : 0 ≤ β) (hkn : k ≤ n) (t0 : ℕ)
    (hv : ⌊β * t0⌋₊ ≤ n) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) ≤
      ∑ t ∈ Icc (1:ℕ) t0, (n.choose ⌊β * t⌋₊ : ℝ) * (m.choose t : ℝ) *
        (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) := by
  have := Vendor.clause_nonempty n k hkn
  refine (Vendor.favg_mono (expFail_pointwise hβ t0 hv)).trans ?_
  rw [Vendor.favg_sum]
  apply sum_le_sum
  intro t _
  rw [Vendor.favg_sum]
  have hterm : ∀ W ∈ (univ : Finset (Fin n)).powersetCard ⌊β * t⌋₊,
      Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        ∑ I ∈ (univ : Finset (Fin m)).powersetCard t,
          ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0)) ≤
      (m.choose t : ℝ) * (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) := by
    intro W hW
    rw [Vendor.favg_sum]
    have hWc := (mem_powersetCard.mp hW).2
    calc ∑ I ∈ (univ : Finset (Fin m)).powersetCard t, Vendor.favg
            (fun w : Fin m → Vendor.Clause n k =>
              ∏ i ∈ I, (if (w i).1.1 ⊆ W then (1:ℝ) else 0))
        ≤ ∑ _I ∈ (univ : Finset (Fin m)).powersetCard t,
            (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) := by
          apply sum_le_sum
          intro I hI
          rw [Vendor.favg_pi_on I (fun c : Vendor.Clause n k =>
            if c.1.1 ⊆ W then (1:ℝ) else 0), (mem_powersetCard.mp hI).2, pow_mul]
          apply pow_le_pow_left₀ (Vendor.favg_nonneg fun _ => by split_ifs <;> norm_num)
          have := Vendor.containing_support_bound (k := k) hkn W
          rw [hWc] at this
          exact this
      _ = _ := by simp
  calc ∑ W ∈ (univ : Finset (Fin n)).powersetCard ⌊β * t⌋₊, _
      ≤ ∑ _W ∈ (univ : Finset (Fin n)).powersetCard ⌊β * t⌋₊,
          (m.choose t : ℝ) * (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) := sum_le_sum hterm
    _ = _ := by simp [mul_assoc]

/-- The per-`t` bound. -/
lemma exp_term_le {α β : ℝ} (hα : 0 ≤ α) (hβ1 : 1 ≤ β) (hβk : β + 5 / 4 ≤ k)
    {n m t : ℕ} (hn : 0 < n) (hm : (m : ℝ) ≤ α * n) (ht : 1 ≤ t)
    (hy : expA α β k ^ 4 * β * t / n ≤ 1 / 16) :
    (n.choose ⌊β * t⌋₊ : ℝ) * (m.choose t : ℝ) * (((⌊β * t⌋₊ : ℕ) : ℝ) / n) ^ (k * t) ≤
      16 * (expA α β k ^ 4 * β / n) * (t * (1 / 2) ^ t) := by
  set A := expA α β k with hAdef
  have hA1 : 1 ≤ A := one_le_expA hα hβ1 k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set v := ⌊β * t⌋₊ with hvdef
  have hv : (v : ℝ) ≤ β * t := Nat.floor_le (by positivity)
  have hvt : v + t ≤ k * t := by
    have : (v : ℝ) + t ≤ (k : ℝ) * t := by nlinarith
    exact_mod_cast this
  set c := k * t - v - t with hcdef
  have hc : v + t + c = k * t := by omega
  have hcr : (c : ℝ) = k * t - v - t := by
    have : ((v + t + c : ℕ) : ℝ) = ((k * t : ℕ) : ℝ) := by rw [hc]
    push_cast at this
    linarith
  have h4c : t ≤ 4 * c := by
    have : (t : ℝ) ≤ 4 * c := by rw [hcr]; nlinarith
    exact_mod_cast this
  have hc1 : 1 ≤ c := by omega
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
  have hstep2 : A ^ t * x ^ c ≤ (A ^ 4 * x) ^ c := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA1 h4c) (by positivity)
  set y := A ^ 4 * x with hydef
  have hy0 : 0 ≤ y := by positivity
  have hy' : y ≤ 1 / 16 := by
    rw [hydef, hxdef]
    calc A ^ 4 * (β * t / n) = A ^ 4 * β * t / n := by ring
      _ ≤ 1 / 16 := hy
  have hstep3 : y ^ c ≤ 16 * y * (1 / 2) ^ t := by
    obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    rw [hc'] at h4c ⊢
    have h1 : y ^ c' ≤ (1 / 16) ^ c' := pow_le_pow_left₀ hy0 hy' _
    have h2 : ((1 : ℝ) / 16) ^ c' = 16 * (1 / 2) ^ (4 * (c' + 1)) := by
      rw [pow_mul]; norm_num [pow_succ]; ring
    have h3 : ((1 : ℝ) / 2) ^ (4 * (c' + 1)) ≤ (1 / 2) ^ t :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) h4c
    have h4 : y ^ c' ≤ 16 * (1 / 2) ^ t := by rw [h2] at h1; linarith
    calc y ^ (c' + 1) = y * y ^ c' := by ring
      _ ≤ y * (16 * (1 / 2) ^ t) := mul_le_mul_of_nonneg_left h4 hy0
      _ = 16 * y * (1 / 2) ^ t := by ring
  calc _ ≤ A ^ t * x ^ c := hstep1
    _ ≤ y ^ c := hstep2
    _ ≤ 16 * y * (1 / 2) ^ t := hstep3
    _ = 16 * (A ^ 4 * β / n) * (t * (1 / 2) ^ t) := by
        rw [hydef, hxdef]; ring

lemma sum_mul_half_pow_le (s : Finset ℕ) : ∑ t ∈ s, (t : ℝ) * (1 / 2) ^ t ≤ 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2) (by norm_num)
  have h2 : ((1 : ℝ) / 2) / (1 - 1 / 2) ^ 2 = 2 := by norm_num
  rw [h2] at h
  exact sum_le_hasSum s (fun t _ => by positivity) h

/-- The expansion constant `δ = 1/(16 A⁴ β)`. -/
noncomputable def expDelta (α β : ℝ) (k : ℕ) : ℝ := 1 / (16 * expA α β k ^ 4 * β)

open Classical in
/-- **Event 1.** For `n ≥ k`, `n ≥ 1`, `m ≤ αn` and `t0 ≤ δ n`, expansion fails with
probability at most `32 A⁴ β / n`. -/
theorem expFail_prob_le {α β : ℝ} (hα : 0 ≤ α) (hβ1 : 1 ≤ β) (hβk : β + 5 / 4 ≤ k)
    (hkn : k ≤ n) (hn : 0 < n) (hm : (m : ℝ) ≤ α * n) (t0 : ℕ)
    (ht0 : (t0 : ℝ) ≤ expDelta α β k * n) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) ≤
      32 * expA α β k ^ 4 * β / n := by
  set A := expA α β k
  have hA1 : 1 ≤ A := one_le_expA hα hβ1 k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : expDelta α β k * (16 * A ^ 4 * β) = 1 := by
    unfold expDelta
    change 1 / (16 * A ^ 4 * β) * (16 * A ^ 4 * β) = 1
    have : 0 < 16 * A ^ 4 * β := by positivity
    field_simp
  have hDpos : 0 < expDelta α β k := by unfold expDelta; positivity
  have hv : ⌊β * t0⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    have h1 : β * expDelta α β k ≤ 1 := by
      have : β * expDelta α β k * (16 * A ^ 4) = 1 := by rw [← hD]; ring
      have h16 : 1 ≤ 16 * A ^ 4 := by nlinarith [one_le_pow₀ (n := 4) hA1]
      nlinarith
    calc β * t0 ≤ β * (expDelta α β k * n) := mul_le_mul_of_nonneg_left ht0 (by linarith)
      _ = β * expDelta α β k * n := by ring
      _ ≤ 1 * n := mul_le_mul_of_nonneg_right h1 hn'.le
      _ = n := one_mul _
  refine (expFail_prob_le_sum (by linarith) hkn t0 hv).trans ?_
  calc _ ≤ ∑ t ∈ Icc 1 t0, 16 * (A ^ 4 * β / n) * (t * (1 / 2) ^ t) := by
        apply sum_le_sum
        intro t ht
        obtain ⟨ht1, htt⟩ := mem_Icc.mp ht
        apply exp_term_le hα hβ1 hβk hn hm ht1
        have htr : (t : ℝ) ≤ expDelta α β k * n :=
          le_trans (by exact_mod_cast htt) ht0
        rw [div_le_iff₀ hn']
        calc A ^ 4 * β * t ≤ A ^ 4 * β * (expDelta α β k * n) :=
              mul_le_mul_of_nonneg_left htr (by positivity)
          _ = expDelta α β k * (16 * A ^ 4 * β) / 16 * n := by ring
          _ = 1 / 16 * n := by rw [hD]
    _ = 16 * (A ^ 4 * β / n) * ∑ t ∈ Icc 1 t0, (t : ℝ) * (1 / 2) ^ t := by
        rw [mul_sum]
    _ ≤ 16 * (A ^ 4 * β / n) * 2 :=
        mul_le_mul_of_nonneg_left (sum_mul_half_pow_le _) (by positivity)
    _ = 32 * A ^ 4 * β / n := by ring

end ObddLB
