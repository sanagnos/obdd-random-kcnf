/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.FinalObdd
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fintype.Vector

/-!
# Sub-criticality from the theorem of Fountoulakis, Panagiotou and Steger (paper Lemma `lem:fps`)

Fountoulakis–Panagiotou–Steger (*On the insertion time of cuckoo hashing*, arXiv:1006.1231v3,
§2.1 and Theorem 2.2) work in the random multi-hypergraph `H*_{n,m,k}` on `[n]` with `m` edges,
"each one chosen independently and uniformly at random with replacement among all
`k`-multisubsets of the vertex set". Their Theorem 2.2: for `0 < ε < 1`, `k ≥ 3` and
`m = ⌊(1−ε) c*_k n⌋` there is `δ > 0` such that, with probability `1 − o(1)`,
`e(V') < (1−δ)|V'|` for all nonempty `V' ⊆ [n]`, where `e(V')` counts, with multiplicity, the
edges all of whose vertices lie in `V'`.

Here that model is `Fin m → Sym (Fin n) k` with the uniform average (`Sym (Fin n) k` is the
type of `k`-multisubsets of `Fin n`), and the property is `FPSEvent δ`.

* `FPSEvent δ e`: the property of their Theorem 2.2, for a tuple `e` of `k`-multisubsets.
* `SubcritEvent δ w`: the same property for the supports of the clause positions of `w`.
* `subcrit_of_fps`: **the transfer** (paper Lemma `lem:fps`). If `FPSEvent δ` holds with
  probability tending to `1` in `H*_{n,⌊αn⌋,k}`, then `SubcritEvent δ` holds with probability
  tending to `1` for the random `k`-CNF with `⌊α n⌋` clauses. Proof by counting: a `k`-subset
  is a `k`-multisubset, every tuple of `k`-multisubsets comes from at most `2^{km}` formulas,
  and `(C(n+k−1,k)/C(n,k))^m ≤ e^{4k²α}` for `n ≥ 4k`; so the failure probability grows by at
  most the factor `e^{4k²α}`. (This is conditioning on all edges having `k` distinct vertices.)
* `SubcritEvent.herDens`: on `SubcritEvent δ`, the formula has hereditary density
  `≤ max (1−δ) 0`.
* **`random_kcnf_final_obdd_fps`**: paper Theorem `thm:final`, OBDD part, with the conclusion
  of FPS Theorem 2.2 at density `α`, in their model, as hypothesis, and the dense part as a
  hypothesis in this model.
-/

open Finset Filter

namespace ObddLB

section FPS

open Classical

variable {n m k : ℕ}

/-- The property of FPS Theorem 2.2 for a multi-hypergraph given as a tuple of `k`-multisubsets
of `Fin n`: every nonempty vertex set `V` contains fewer than `(1−δ)|V|` edges. -/
def FPSEvent (δ : ℝ) (e : Fin m → Sym (Fin n) k) : Prop :=
  ∀ V : Finset (Fin n), V.Nonempty →
    ((univ.filter fun i : Fin m => ∀ v ∈ e i, v ∈ V).card : ℝ) < (1 - δ) * V.card

/-- The same property for the supports of the clause positions of a formula. -/
def SubcritEvent (δ : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ V : Finset (Fin n), V.Nonempty →
    ((univ.filter fun i : Fin m => ∀ v ∈ (w i).1.1, v ∈ V).card : ℝ) < (1 - δ) * V.card

/-- A `k`-subset as a `k`-multisubset. -/
def symOf (s : {s : Finset (Fin n) // s.card = k}) : Sym (Fin n) k := Sym.mk s.1.val s.2

lemma symOf_injective : Function.Injective (symOf (n := n) (k := k)) := by
  intro a b h
  exact Subtype.ext (Finset.val_inj.mp (congrArg Subtype.val h))

lemma mem_symOf {s : {s : Finset (Fin n) // s.card = k}} {v : Fin n} :
    v ∈ symOf s ↔ v ∈ s.1 := Iff.rfl

lemma subcrit_iff (δ : ℝ) (w : Fin m → Vendor.Clause n k) :
    SubcritEvent δ w ↔ FPSEvent δ (fun i => symOf (w i).1) := Iff.rfl

/-- A support has exactly `2^k` clauses. -/
lemma clause_fiber_card (s : {s : Finset (Fin n) // s.card = k}) :
    (univ.filter fun c : Vendor.Clause n k => c.1 = s).card = 2 ^ k := by
  have key : (univ.filter fun c : (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool) =>
      c.1 = s).card = 2 ^ k := by
    have h : (univ.filter fun c : (s : {s : Finset (Fin n) // s.card = k}) × (s.1 → Bool) =>
        c.1 = s) = (univ : Finset (s.1 → Bool)).map (Function.Embedding.sigmaMk s) := by
      ext ⟨s', g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.sigmaMk_apply]
      constructor
      · rintro rfl
        exact ⟨g, rfl⟩
      · rintro ⟨g', h⟩
        exact (congrArg Sigma.fst h).symm
    rw [h, Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, s.2]
  exact key

/-- **Counting.** The formulas whose supports fail the property number at most `2^{km}` times
the multi-hypergraphs that fail it. -/
lemma fail_card_le (δ : ℝ) :
    (univ.filter fun w : Fin m → Vendor.Clause n k => ¬ SubcritEvent δ w).card ≤
      (2 ^ k) ^ m * (univ.filter fun e : Fin m → Sym (Fin n) k => ¬ FPSEvent δ e).card := by
  set Ψ : (Fin m → Vendor.Clause n k) → (Fin m → Sym (Fin n) k) :=
    fun w i => symOf (w i).1 with hΨ
  set A := univ.filter fun w : Fin m → Vendor.Clause n k => ¬ SubcritEvent δ w with hA
  have himg : A.image Ψ ⊆ univ.filter fun e : Fin m → Sym (Fin n) k => ¬ FPSEvent δ e := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hw).2 ((subcrit_iff δ w).mpr h)⟩
  refine (card_le_mul_card_image A ((2 ^ k) ^ m) ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card himg))
  intro e he
  obtain ⟨w0, -, rfl⟩ := mem_image.mp he
  calc (A.filter fun w => Ψ w = Ψ w0).card
      ≤ (Fintype.piFinset fun i : Fin m =>
          univ.filter fun c : Vendor.Clause n k => c.1 = (w0 i).1).card := by
        apply card_le_card
        intro w hw
        rw [Fintype.mem_piFinset]
        intro i
        have := congrFun (mem_filter.mp hw).2 i
        exact mem_filter.mpr ⟨mem_univ _, symOf_injective this⟩
    _ = (2 ^ k) ^ m := by
        rw [Fintype.card_piFinset]
        simp [clause_fiber_card]

/-- The failure probability of an event, as a count. -/
lemma favg_fail {X : Type*} [Fintype X] (E : X → Prop) :
    Vendor.favg (fun x => if E x then (0:ℝ) else 1) =
      ((univ.filter fun x => ¬ E x).card : ℝ) / Fintype.card X := by
  have h : ((univ.filter fun x => ¬ E x).card : ℝ) = ∑ x, (if E x then (0:ℝ) else 1) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : E x <;> simp [hx]
  rw [Vendor.favg, h]

/-- `(C(n+k−1,k)/C(n,k))^m ≤ e^{4k²α}` for `n ≥ 4k` and `m ≤ α n`. -/
lemma sym_ratio_le {α : ℝ} (hk : 1 ≤ k) (hn : 4 * k ≤ n) (hm : (m : ℝ) ≤ α * n) :
    (((n + k - 1).choose k : ℝ) / (n.choose k : ℝ)) ^ m ≤ Real.exp (4 * (k : ℝ) ^ 2 * α) := by
  have hnr : 4 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : k.factorial * (n + k - 1).choose k ≤ (n + k - 1) ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h2 : (n + 1 - k) ^ k ≤ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial n k
  have ca : ((n + k - 1 : ℕ) : ℝ) = n + k - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have cb : ((n + 1 - k : ℕ) : ℝ) = n + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have ha0 : (0 : ℝ) ≤ n + k - 1 := by linarith
  have hb0 : (0 : ℝ) < n + 1 - k := by linarith
  have hC0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h1' : (k.factorial : ℝ) * (n + k - 1).choose k ≤ ((n : ℝ) + k - 1) ^ k := by
    rw [← ca]; exact_mod_cast h1
  have h2' : ((n : ℝ) + 1 - k) ^ k ≤ k.factorial * n.choose k := by
    rw [← cb]; exact_mod_cast h2
  have hratio : ((n + k - 1).choose k : ℝ) / (n.choose k : ℝ) ≤
      (((n : ℝ) + k - 1) / ((n : ℝ) + 1 - k)) ^ k := by
    rw [div_pow, div_le_div_iff₀ hC0 (pow_pos hb0 k)]
    calc ((n + k - 1).choose k : ℝ) * ((n : ℝ) + 1 - k) ^ k
        ≤ ((n + k - 1).choose k : ℝ) * (k.factorial * n.choose k) :=
          mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg _)
      _ = (k.factorial * (n + k - 1).choose k : ℝ) * n.choose k := by ring
      _ ≤ ((n : ℝ) + k - 1) ^ k * n.choose k := mul_le_mul_of_nonneg_right h1' hC0.le
  set y : ℝ := 4 * (k : ℝ) / n with hy
  have hyn : y * n = 4 * k := div_mul_cancel₀ _ hn0.ne'
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hx : ((n : ℝ) + k - 1) / ((n : ℝ) + 1 - k) ≤ Real.exp y := by
    refine le_trans ?_ (Real.add_one_le_exp y)
    rw [div_le_iff₀ hb0]
    have hb2 : (n : ℝ) / 2 ≤ n + 1 - k := by linarith
    have := mul_le_mul_of_nonneg_left hb2 hy0
    linarith
  have hym : y * m ≤ 4 * k * α := by
    have h5 := mul_le_mul_of_nonneg_left hm hy0
    have e : y * (α * n) = 4 * k * α := by
      rw [show y * (α * n) = α * (y * n) by ring, hyn]; ring
    linarith
  calc (((n + k - 1).choose k : ℝ) / (n.choose k : ℝ)) ^ m
      ≤ ((((n : ℝ) + k - 1) / ((n : ℝ) + 1 - k)) ^ k) ^ m :=
        pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hC0.le) hratio m
    _ ≤ (Real.exp y ^ k) ^ m :=
        pow_le_pow_left₀ (pow_nonneg (div_nonneg ha0 hb0.le) k)
          (pow_le_pow_left₀ (div_nonneg ha0 hb0.le) hx k) m
    _ = Real.exp (m * (k * y)) := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    _ ≤ Real.exp (4 * (k : ℝ) ^ 2 * α) := by
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hym (by linarith : (0 : ℝ) ≤ k)
        nlinarith

/-- **The transfer from `H*_{n,m,k}` to the random `k`-CNF** (paper Lemma `lem:fps`). -/
theorem subcrit_of_fps (k : ℕ) (hk : 1 ≤ k) (α : ℝ) (hα : 0 ≤ α) (δ : ℝ)
    (hF : Tendsto (fun n : ℕ => Vendor.favg (fun e : Fin ⌊α * n⌋₊ → Sym (Fin n) k =>
      if FPSEvent δ e then (0:ℝ) else 1)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SubcritEvent δ w then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hlim := hF.const_mul (Real.exp (4 * (k : ℝ) ^ 2 * α))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun n => Vendor.favg_nonneg fun w => by
    split_ifs <;> norm_num) (eventually_atTop.mpr ⟨4 * k, fun n hn => ?_⟩) hlim
  have hmle : ((⌊α * n⌋₊ : ℕ) : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  generalize ⌊α * (n : ℝ)⌋₊ = m at hmle ⊢
  have hK := sym_ratio_le (k := k) (n := n) (m := m) hk hn hmle
  have hcount := fail_card_le (n := n) (m := m) (k := k) δ
  have c1 : Fintype.card (Fin m → Vendor.Clause n k) = (n.choose k * 2 ^ k) ^ m := by
    rw [Fintype.card_fun, Vendor.clause_card, Fintype.card_fin]
  have c2 : Fintype.card (Fin m → Sym (Fin n) k) = ((n + k - 1).choose k) ^ m := by
    rw [Fintype.card_fun, Sym.card_sym_eq_choose, Fintype.card_fin, Fintype.card_fin]
  have hC0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have hS0 : (0 : ℝ) < (n + k - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have h2k : (0 : ℝ) < (2 ^ k) ^ m := by positivity
  rw [favg_fail, favg_fail, c1, c2]
  set A : ℕ := (univ.filter fun w : Fin m → Vendor.Clause n k => ¬ SubcritEvent δ w).card
  set A' : ℕ := (univ.filter fun e : Fin m → Sym (Fin n) k => ¬ FPSEvent δ e).card
  have hA : (A : ℝ) ≤ (2 ^ k) ^ m * A' := by exact_mod_cast hcount
  have e1 : (A : ℝ) / ((n.choose k : ℝ) * 2 ^ k) ^ m ≤ A' / (n.choose k : ℝ) ^ m := by
    rw [mul_pow, div_le_div_iff₀ (mul_pos (pow_pos hC0 m) h2k) (pow_pos hC0 m)]
    calc (A : ℝ) * (n.choose k : ℝ) ^ m
        ≤ ((2 ^ k) ^ m * A') * (n.choose k : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hA (pow_pos hC0 m).le
      _ = A' * ((n.choose k : ℝ) ^ m * (2 ^ k) ^ m) := by ring
  have e2 : (A' : ℝ) / (n.choose k : ℝ) ^ m =
      (((n + k - 1).choose k : ℝ) / (n.choose k : ℝ)) ^ m *
        (A' / ((n + k - 1).choose k : ℝ) ^ m) := by
    have hSm : ((n + k - 1).choose k : ℝ) ^ m ≠ 0 := (pow_pos hS0 m).ne'
    have hCm : (n.choose k : ℝ) ^ m ≠ 0 := (pow_pos hC0 m).ne'
    rw [div_pow]
    field_simp
  have e3 := mul_le_mul_of_nonneg_right hK
    (div_nonneg (Nat.cast_nonneg A') (pow_pos hS0 m).le)
  push_cast
  exact (e1.trans_eq e2).trans e3

/-- On `SubcritEvent δ` the formula has hereditary density at most `max (1−δ) 0`. -/
lemma SubcritEvent.herDens {δ : ℝ} {w : Fin m → Vendor.Clause n k} (hk : 1 ≤ k)
    (h : SubcritEvent δ w) :
    ∀ T ⊆ formulaOf w, (T.card : ℝ) ≤ max (1 - δ) 0 * ((varsOf T).card : ℝ) := by
  intro T hT
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp only [card_empty, Nat.cast_zero]
    exact mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  obtain ⟨C0, hC0⟩ := hne
  have hsub : ∀ C ∈ T, C.vars ⊆ varsOf T := fun C hC v hv => mem_biUnion.mpr ⟨C, hC, hv⟩
  have hV : (varsOf T).Nonempty := by
    have hc : C0.vars.card = k := formulaOf_vars_card w C0 (hT hC0)
    have hne0 : C0.vars.Nonempty := card_pos.mp (by omega)
    exact hne0.mono (hsub C0 hC0)
  have hcard : T.card ≤
      (univ.filter fun i : Fin m => ∀ v ∈ (w i).1.1, v ∈ varsOf T).card := by
    have himg : T ⊆ (univ.filter fun i : Fin m => ∀ v ∈ (w i).1.1, v ∈ varsOf T).image
        (fun i => toClause (w i)) := by
      intro C hC
      obtain ⟨i, rfl⟩ := mem_formulaOf.mp (hT hC)
      refine mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, fun v hv => hsub _ hC ?_⟩, rfl⟩
      rw [toClause_vars]
      exact hv
    exact (card_le_card himg).trans card_image_le
  have h1 := h (varsOf T) hV
  have h2 : (T.card : ℝ) ≤
      ((univ.filter fun i : Fin m => ∀ v ∈ (w i).1.1, v ∈ varsOf T).card : ℝ) := by
    exact_mod_cast hcard
  have h3 : (1 - δ) * ((varsOf T).card : ℝ) ≤ max (1 - δ) 0 * (varsOf T).card :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
  linarith

/-- **Theorem `thm:final`, OBDD part, modulo FPS Theorem 2.2 (in its own model) and the dense
part.** For `k ≥ 3` and `α > 0`: if in `H*_{n,⌊αn⌋,k}`, for some `δ > 0`, with probability
tending to `1` every nonempty vertex set `V` contains fewer than `(1−δ)|V|` edges, and with
probability tending to `1` the random `k`-CNF has a subfamily of density `> d` for a constant
`d > 1/(k − 5/4)`, then there is `c > 0` such that, with probability tending to `1`, the
formula is satisfiable and in every order every OBDD for it has at least `2^{cn} − 2` internal
nodes. -/
theorem random_kcnf_final_obdd_fps (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / betaK k < d)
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
  refine random_kcnf_final_obdd k hk α hα (max (1 - δ) 0) (le_max_right _ _)
    (max_lt (by linarith) one_pos) d hd ?_ hD
  exact whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w h => h.herDens (by omega)) hS

end FPS

end ObddLB
