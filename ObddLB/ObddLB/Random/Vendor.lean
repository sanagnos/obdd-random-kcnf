/-
Copyright (c) 2026 OpenAI and Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (openai/math, original code), Stelios Anagnostopoulos (adaptation)
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Field

/-!
# Vendored: the uniform random k-clause model and finite averages

Copied/adapted from **openai/math**, commit `7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a`,
licensed under the Apache License, Version 2.0 (a copy is in `LICENSE-openai-math`
at the root of this Lean project). Source files:

* `lean/OAI/Probability/SATVariance/Model.lean` — `Clause n k`;
* `lean/OAI/Probability/SATVariance/MarkovReplacement.lean` — `favg`, `favg_mono`,
  `favg_const`, `favg_mul`, `favg_nonneg`, `favg_add`, `favg_sub`;
* `lean/OAI/Probability/SATVariance/FiniteVariance.lean` — `favg_sum`;
* `lean/OAI/Probability/SATVariance/FiberRefresh.lean` — `favg_pi_product`;
* `lean/OAI/Probability/SATVariance/ClauseCombinatorics.lean` — `support_card`,
  `clause_card`, `clause_nonempty`;
* `lean/OAI/Probability/SATVariance/FrozenReplacement.lean` — `killRatio` and
  `killRatio_le_density_pow` with its helper lemmas;
* `lean/OAI/Probability/SATVariance/HallSatisfiability.lean` — `favg_support`,
  `containing_support_probability`, `containing_support_bound`, `favg_pi_on`.

Modifications: moved from namespace `OAI.RandomKSAT` to `ObddLB.Vendor`; dropped the
measure-theoretic parts (`clauseLaw`, `streamLaw`, measurable-space instances) and
everything not listed above; replaced `import Mathlib` by targeted imports; replaced
`open scoped Classical` by local `classical` where needed; explicit universe
annotations removed. Proofs are otherwise as in the source, with small adjustments
needed to compile against the targeted imports.

The model: `Clause n k` is a `k`-subset of `Fin n` (the support) with a sign for each
of its variables. A formula with `m` clauses is `w : Fin m → Clause n k`; averaging
with `favg` over all such `w` is `m` independent uniform clauses (with replacement).
-/

namespace ObddLB

namespace Vendor

/-- A `k`-clause over `Fin n`: a `k`-element support and a sign for each variable. -/
def Clause (n k : ℕ) :=
  (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)

instance clauseFintype (n k : ℕ) : Fintype (Clause n k) := by
  classical
  unfold Clause
  infer_instance

/-- The uniform average of a real function on a finite type (`0` on an empty type). -/
noncomputable def favg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

lemma favg_mono {α : Type*} [Fintype α] {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    favg f ≤ favg g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

lemma favg_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    favg (fun _ : α => c) = c := by
  simp [favg, Fintype.card_ne_zero]

lemma favg_mul {α : Type*} [Fintype α] (c : ℝ) (f : α → ℝ) :
    favg (fun a => c * f a) = c * favg f := by
  simp only [favg, ← Finset.mul_sum]
  ring

lemma favg_nonneg {α : Type*} [Fintype α] {f : α → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ favg f := by
  exact div_nonneg (Finset.sum_nonneg fun a _ => h a) (by positivity)

lemma favg_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    favg (fun a => f a + g a) = favg f + favg g := by
  simp only [favg, Finset.sum_add_distrib, add_div]

lemma favg_sub {α : Type*} [Fintype α] (f g : α → ℝ) :
    favg (fun a => f a - g a) = favg f - favg g := by
  simp only [favg, Finset.sum_sub_distrib, sub_div]

lemma favg_sum {α : Type*} {ι : Type*} [Fintype α] (s : Finset ι) (f : ι → α → ℝ) :
    favg (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, favg (f i) := by
  simp only [favg, Finset.sum_div]
  exact Finset.sum_comm

lemma favg_pi_product {ι : Type*} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (f : ι → α → ℝ) :
    favg (fun x : ι → α => ∏ i, f i (x i)) = ∏ i, favg (f i) := by
  classical
  unfold favg
  rw [← Fintype.prod_sum, Finset.prod_div_distrib]
  simp

lemma favg_pi_on {ι : Type*} {α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [Nonempty α] (I : Finset ι) (f : α → ℝ) :
    favg (fun w : ι → α => ∏ i ∈ I, f (w i)) = (favg f) ^ I.card := by
  have he (w : ι → α) : (∏ i ∈ I, f (w i)) = ∏ i, if i ∈ I then f (w i) else 1 := by
    symm
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp
  simp only [he]
  change favg (fun w : ι → α => ∏ i, (fun i a => if i ∈ I then f a else 1) i (w i)) = _
  rw [favg_pi_product (fun i a => if i ∈ I then f a else 1)]
  have hh (i : ι) : favg (fun a => if i ∈ I then f a else 1) =
      if i ∈ I then favg f else 1 := by
    split_ifs <;> simp [favg_const]
  simp only [hh]
  rw [← Finset.prod_filter]
  have he' : Finset.univ.filter (fun i => i ∈ I) = I := by ext i; simp
  rw [he', Finset.prod_const]

lemma support_card (n k : ℕ) :
    Fintype.card {s : Finset (Fin n) // s.card = k} = n.choose k := by
  classical
  rw [Fintype.card_of_subtype ((Finset.univ : Finset (Fin n)).powersetCard k)
    (by intro s; simp)]
  simp

lemma clause_card (n k : ℕ) : Fintype.card (Clause n k) = n.choose k * 2 ^ k := by
  classical
  change Fintype.card ((s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool)) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  trans ∑ _ : {s : Finset (Fin n) // s.card = k}, 2 ^ k
  · apply Finset.sum_congr rfl
    intro s _
    rw [s.property]
  · rw [Finset.sum_const, Finset.card_univ, support_card, smul_eq_mul]

lemma clause_nonempty (n k : ℕ) (hkn : k ≤ n) : Nonempty (Clause n k) := by
  rw [← Fintype.card_pos_iff, clause_card]
  exact Nat.mul_pos (Nat.choose_pos hkn) (pow_pos (by decide) _)

/-- `C(b,s) / (2^s C(u,s))`. -/
noncomputable def killRatio (u b s : ℕ) : ℝ := (b.choose s : ℝ) / (2 ^ s * u.choose s)

lemma killRatio_zero (u b : ℕ) : killRatio u b 0 = 1 := by
  simp [killRatio]

lemma killRatio_eq_zero {u b s : ℕ} (hbs : b < s) : killRatio u b s = 0 := by
  simp [killRatio, Nat.choose_eq_zero_of_lt hbs]

lemma killRatio_succ {u b s : ℕ} (hsu : s < u) (hsb : s ≤ b) :
    killRatio u b (s + 1) = killRatio u b s * ((b : ℝ) - s) / (2 * (u - s)) := by
  have hu : (0 : ℝ) < u.choose s := by exact_mod_cast Nat.choose_pos hsu.le
  have hu' : (0 : ℝ) < u.choose (s+1) := by exact_mod_cast Nat.choose_pos hsu
  have hus : (0 : ℝ) < (u : ℝ) - s := sub_pos.mpr (by exact_mod_cast hsu)
  have hb := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq b s)
  have hn := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq u s)
  push_cast [Nat.cast_sub hsb] at hb
  push_cast [Nat.cast_sub hsu.le] at hn
  unfold killRatio
  rw [pow_succ]
  apply (div_eq_iff (by positivity : (2 : ℝ)^s * 2 * u.choose (s+1) ≠ 0)).2
  field_simp
  nlinarith [mul_pos hu hus]

lemma killRatio_le_density_pow {u b s : ℕ} (hbu : b ≤ u) (hsu : s ≤ u) :
    killRatio u b s ≤ ((b : ℝ) / (2 * u)) ^ s := by
  induction s with
  | zero => simp [killRatio_zero]
  | succ s ih =>
    by_cases hbs : b < s+1
    · rw [killRatio_eq_zero hbs]
      positivity
    · have hsb : s ≤ b := by omega
      have hsu' : s < u := by omega
      have hus : (0 : ℝ) < (u : ℝ) - s := sub_pos.mpr (by exact_mod_cast hsu')
      have hu : (0 : ℝ) < u := by exact_mod_cast (Nat.zero_le s).trans_lt hsu'
      have hbu' : (b : ℝ) ≤ u := by exact_mod_cast hbu
      have hs : (0 : ℝ) ≤ s := by positivity
      have hfactor : ((b : ℝ)-s) / (2 * (u-s)) ≤ (b : ℝ)/(2*u) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith
      rw [killRatio_succ hsu' hsb, mul_div_assoc, pow_succ]
      have hbs₀ : (0 : ℝ) ≤ (b : ℝ) - s := sub_nonneg.mpr (by exact_mod_cast hsb)
      exact mul_le_mul (ih (by omega)) hfactor (by positivity) (by positivity)

lemma favg_support {n k : ℕ} (f : {s : Finset (Fin n) // s.card = k} → ℝ) :
    favg (fun c : Clause n k => f c.1) = favg f := by
  classical
  unfold favg
  change (∑ c : (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool), f c.1) /
    Fintype.card (Clause n k) = _
  rw [Fintype.sum_sigma, clause_card, support_card]
  have he (s : {s : Finset (Fin n) // s.card = k}) :
      (∑ _ : s.1 → Bool, f s) = 2^k * f s := by
    simp [s.property]
  simp only [he, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hp : (2:ℝ)^k ≠ 0 := by positivity
  field_simp

lemma containing_support_probability {n k : ℕ} (W : Finset (Fin n)) :
    favg (fun c : Clause n k => if c.1.1 ⊆ W then (1:ℝ) else 0) =
      (W.card.choose k : ℝ) / (n.choose k) := by
  classical
  have he0 := favg_support (fun s : {s : Finset (Fin n) // s.card = k} =>
    if s.val ⊆ W then (1:ℝ) else 0)
  rw [he0]
  unfold favg
  rw [support_card, Finset.sum_boole]
  congr 1
  have he : {s : {s : Finset (Fin n) // s.card = k} // s.1 ⊆ W} ≃
      {s : Finset (Fin n) // s ⊆ W ∧ s.card = k} :=
    { toFun := fun s => ⟨s.1.1, s.2, s.1.2⟩
      invFun := fun s => ⟨⟨s.1, s.2.2⟩, s.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc := Fintype.card_congr he
  rw [Fintype.card_of_subtype (W.powersetCard k) (by intro s; simp)] at hc
  simpa only [Fintype.card_subtype, Finset.card_powersetCard] using
    congrArg (fun x : ℕ => (x:ℝ)) hc

lemma containing_support_bound {n k : ℕ} (hkn : k ≤ n) (W : Finset (Fin n)) :
    favg (fun c : Clause n k => if c.1.1 ⊆ W then (1:ℝ) else 0) ≤
      ((W.card : ℝ) / n) ^ k := by
  rw [containing_support_probability]
  have hb : W.card ≤ n := (Finset.card_le_univ W).trans_eq (Fintype.card_fin n)
  have hh := mul_le_mul_of_nonneg_left (killRatio_le_density_pow hb hkn)
    (show (0:ℝ) ≤ 2^k by positivity)
  have hn0 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have he1 : (2:ℝ)^k * killRatio n W.card k = (W.card.choose k : ℝ) / (n.choose k) := by
    unfold killRatio
    field_simp
  have he2 : (2:ℝ)^k * ((W.card:ℝ) / (2*n))^k = ((W.card:ℝ) / n)^k := by
    rw [← mul_pow]
    congr 1
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : (n:ℝ) ≠ 0 := by positivity
      field_simp
  rw [he1, he2] at hh
  exact hh

end Vendor

end ObddLB
