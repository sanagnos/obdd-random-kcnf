/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.PolyCompile
import ObddLB.Random.Signs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial compilation below the giant-component threshold (paper Theorem `thm:threshold` (ii))

**The imported fact.** The paper cites Schmidt-Pruzan and Shamir (*Component structure in the
evolution of random hypergraphs*, Combinatorica 5 (1985)) "in the form stated in" Behrisch,
Coja-Oghlan and Kang (arXiv:0706.0497v3, §1.1): for `H = H_d(n,m)`, the uniformly random
`d`-uniform hypergraph with `m` edges, and `c = dm/n`, if `c < 1/(d−1) − ε` for a fixed
`ε > 0`, then with high probability every component of `H` has `O(ln n)` vertices. **The 1985
paper itself was not reached** (publisher access only); the statement used here is the one in
Behrisch–Coja-Oghlan–Kang §1.1 (their Theorem 10(i) states the same with an explicit constant).

Here `H_k(n,m)` is `HKM n m k`, the type of `m`-element sets of `k`-subsets of `Fin n`, with
the uniform average, and "every component has at most `s` vertices" is `CompLe E s`.

* `prob_bad_le`: **the transfer.** The probability that the support hypergraph of the random
  `k`-CNF with `m` clauses has a component with more than `s` vertices is at most the
  probability that two clause positions have the same support (bounded by the expansion
  event) plus the probability of the same event in `H_k(n,m)`. (Conditioned on distinct
  supports, the set of supports is uniform: each `m`-set of `k`-sets comes from `m!` tuples
  of supports and `2^{km}` signings, and `m! C(N,m) ≤ N^m`.)
* `PolyCompileEvent K w`: some order and some OBDD(∧) derivation in that order build `⋀ F`
  with every OBDD of at most `n (1 + n^K)` internal nodes.
* **`random_kcnf_poly_compile_allsigns`**, **`random_kcnf_poly_compile`**: paper Theorem
  `thm:threshold` (ii), modulo the fact above as hypothesis in the model `H_k(n,m)`. The
  condition `α < 1/(k(k−1))` does not appear: it enters only through the hypothesis.
-/

open Finset Filter

set_option linter.unusedSectionVars false

namespace ObddLB

section SPS

open Classical

variable {n m k : ℕ}

/-- `H_k(n,m)`: the `m`-element sets of `k`-subsets of `Fin n`. -/
abbrev HKM (n m k : ℕ) : Type :=
  ↥(((univ : Finset (Fin n)).powersetCard k).powersetCard m)

/-- The set of supports of a formula. -/
def suppSet (w : Fin m → Vendor.Clause n k) : Finset (Finset (Fin n)) :=
  univ.image fun i => (w i).1.1

lemma formulaOf_image_vars (w : Fin m → Vendor.Clause n k) :
    (formulaOf w).image Clause.vars = suppSet w := by
  unfold formulaOf suppSet
  rw [image_image]
  exact image_congr fun i _ => toClause_vars (w i)

lemma SameSupp.suppSet_eq {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) :
    suppSet w' = suppSet w := by
  unfold suppSet
  rw [h.supp_eq]

/-- On the expansion event (at `t0 ≥ 2`, `k < 2β`) the supports are distinct. -/
lemma supp_injective_of_not_expFail {β : ℝ} {t0 : ℕ} {w : Fin m → Vendor.Clause n k}
    (h : ¬ ExpFail β t0 w) (ht0 : 2 ≤ t0) (hβk : (k : ℝ) < 2 * β) :
    Function.Injective fun i => (w i).1.1 := by
  intro i j hij
  by_contra hne
  have hI := idxExp_of_not_expFail h {i, j} (by rw [card_pair hne]; exact ht0)
  have hij' : (w i).1.1 = (w j).1.1 := hij
  have hU : ({i, j} : Finset (Fin m)).biUnion (fun l => (w l).1.1) = (w i).1.1 := by
    rw [biUnion_insert, singleton_biUnion, ← hij']
    exact union_self _
  rw [hU, (w i).1.2, card_pair hne] at hI
  push_cast at hI
  linarith

/-- **Counting.** Formulas with distinct supports whose support hypergraph is bad number at
most `2^{km} · m!` times the bad `m`-sets of `k`-sets. -/
lemma suppBad_card_le (s : ℝ) {β : ℝ} (hβk : (k : ℝ) < 2 * β) :
    (univ.filter fun w : Fin m → Vendor.Clause n k =>
        ¬ ExpFail β 2 w ∧ ¬ CompLe (suppSet w) s).card ≤
      (2 ^ k) ^ m * (m.factorial *
        ((((univ : Finset (Fin n)).powersetCard k).powersetCard m).filter
          fun E => ¬ CompLe E s).card) := by
  set A := univ.filter fun w : Fin m → Vendor.Clause n k =>
    ¬ ExpFail β 2 w ∧ ¬ CompLe (suppSet w) s with hA
  let σ : (Fin m → Vendor.Clause n k) → (Fin m → {s : Finset (Fin n) // s.card = k}) :=
    fun w i => (w i).1
  let τ : (Fin m → {s : Finset (Fin n) // s.card = k}) → Finset (Finset (Fin n)) :=
    fun S => univ.image fun i => (S i).1
  -- stage 1: forget the signs
  have h1 : A.card ≤ (2 ^ k) ^ m * (A.image σ).card := by
    refine card_le_mul_card_image A ((2 ^ k) ^ m) fun S hS => ?_
    obtain ⟨w0, -, rfl⟩ := mem_image.mp hS
    calc (A.filter fun w => σ w = σ w0).card
        ≤ (Fintype.piFinset fun i : Fin m =>
            univ.filter fun c : Vendor.Clause n k => c.1 = (w0 i).1).card := by
          apply card_le_card
          intro w hw
          rw [Fintype.mem_piFinset]
          intro i
          exact mem_filter.mpr ⟨mem_univ _, congrFun (mem_filter.mp hw).2 i⟩
      _ = (2 ^ k) ^ m := by
          rw [Fintype.card_piFinset]
          simp [clause_fiber_card]
  -- facts about the image
  have hinj : ∀ S ∈ A.image σ, Function.Injective fun i => (S i).1 := by
    intro S hS
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
    exact supp_injective_of_not_expFail (mem_filter.mp hw).2.1 le_rfl hβk
  -- stage 2: forget the order of the supports
  have h2 : (A.image σ).card ≤ m.factorial * ((A.image σ).image τ).card := by
    refine card_le_mul_card_image (A.image σ) m.factorial fun E hE => ?_
    obtain ⟨S0, hS0, rfl⟩ := mem_image.mp hE
    have hsub : ((A.image σ).filter fun S => τ S = τ S0) ⊆
        (univ : Finset (Equiv.Perm (Fin m))).image fun π : Equiv.Perm (Fin m) => S0 ∘ ⇑π := by
      intro S hS
      obtain ⟨hSA, hτ⟩ := mem_filter.mp hS
      have hex : ∀ i, ∃ j, (S0 j).1 = (S i).1 := by
        intro i
        have hmem : (S i).1 ∈ τ S0 := by
          rw [← hτ]
          exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
        obtain ⟨j, -, hj⟩ := mem_image.mp hmem
        exact ⟨j, hj⟩
      choose f hf using hex
      have hfinj : Function.Injective f := by
        intro i j hij
        apply hinj S hSA
        change (S i).1 = (S j).1
        rw [← hf i, ← hf j, hij]
      refine mem_image.mpr ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj),
        mem_univ _, ?_⟩
      funext i
      exact Subtype.ext (hf i)
    calc ((A.image σ).filter fun S => τ S = τ S0).card
        ≤ ((univ : Finset (Equiv.Perm (Fin m))).image fun π : Equiv.Perm (Fin m) => S0 ∘ ⇑π).card :=
          card_le_card hsub
      _ ≤ (univ : Finset (Equiv.Perm (Fin m))).card := card_image_le
      _ = m.factorial := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  have h3 : (A.image σ).image τ ⊆
      (((univ : Finset (Fin n)).powersetCard k).powersetCard m).filter
        fun E => ¬ CompLe E s := by
    intro E hE
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hE
    have hSinj := hinj S hS
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hS
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, (mem_filter.mp hw).2.2⟩
    · intro e he
      obtain ⟨i, -, rfl⟩ := mem_image.mp he
      exact mem_powersetCard.mpr ⟨subset_univ _, (w i).1.2⟩
    · change (univ.image fun i => (σ w i).1).card = m
      rw [card_image_of_injective _ hSinj, card_univ, Fintype.card_fin]
  calc A.card ≤ (2 ^ k) ^ m * (A.image σ).card := h1
    _ ≤ (2 ^ k) ^ m * (m.factorial * ((A.image σ).image τ).card) :=
        Nat.mul_le_mul_left _ h2
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card h3))

/-- The probability of an event, as a count. -/
lemma favg_ind {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    Vendor.favg (fun x => if P x then (1:ℝ) else 0) =
      ((univ.filter fun x => P x).card : ℝ) / Fintype.card X := by
  have h : ((univ.filter fun x => P x).card : ℝ) = ∑ x, (if P x then (1:ℝ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]
  rw [Vendor.favg, h]

/-- The failure probability of an event, as a count. -/
lemma favg_not {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    Vendor.favg (fun x => if P x then (0:ℝ) else 1) =
      ((univ.filter fun x => ¬ P x).card : ℝ) / Fintype.card X := by
  have h : ((univ.filter fun x => ¬ P x).card : ℝ) = ∑ x, (if P x then (0:ℝ) else 1) := by
    rw [Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by by_cases hx : P x <;> simp [hx]
  rw [Vendor.favg, h]

/-- **The transfer from `H_k(n,m)` to the random `k`-CNF.** -/
theorem prob_bad_le (s : ℝ) {β : ℝ} (hβk : (k : ℝ) < 2 * β) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        if CompLe (suppSet w) s then (0:ℝ) else 1) ≤
      Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β 2 w then (1:ℝ) else 0) +
        Vendor.favg (fun E : HKM n m k => if CompLe E.1 s then (0:ℝ) else 1) := by
  have hpt : ∀ w : Fin m → Vendor.Clause n k,
      (if CompLe (suppSet w) s then (0:ℝ) else 1) ≤
        (if ExpFail β 2 w then (1:ℝ) else 0) +
          (if ¬ ExpFail β 2 w ∧ ¬ CompLe (suppSet w) s then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : ExpFail β 2 w <;> by_cases h2 : CompLe (suppSet w) s <;> simp [h1, h2]
  refine (Vendor.favg_mono hpt).trans ?_
  rw [Vendor.favg_add]
  refine add_le_add le_rfl ?_
  rw [favg_ind, favg_not]
  set HK := ((univ : Finset (Fin n)).powersetCard k).powersetCard m with hHK
  set A : ℕ := (univ.filter fun w : Fin m → Vendor.Clause n k =>
    ¬ ExpFail β 2 w ∧ ¬ CompLe (suppSet w) s).card with hAdef
  set B : ℕ := (HK.filter fun E => ¬ CompLe E s).card with hBdef
  have hB' : (univ.filter fun E : HKM n m k => ¬ CompLe E.1 s).card = B := by
    rw [hBdef]
    exact Finset.card_bij (fun E _ => E.1)
      (fun E hE => mem_filter.mpr ⟨E.2, (mem_filter.mp hE).2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun E hE => ⟨⟨E, (mem_filter.mp hE).1⟩,
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hE).2⟩, rfl⟩)
  have hcount : A ≤ (2 ^ k) ^ m * (m.factorial * B) := suppBad_card_le s hβk
  have c1 : Fintype.card (Fin m → Vendor.Clause n k) = (n.choose k * 2 ^ k) ^ m := by
    rw [Fintype.card_fun, Vendor.clause_card, Fintype.card_fin]
  have c2 : Fintype.card (HKM n m k) = (n.choose k).choose m := by
    rw [Fintype.card_coe, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  rw [hB', c1, c2]
  have hdesc : m.factorial * (n.choose k).choose m ≤ (n.choose k) ^ m := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hnat : A * (n.choose k).choose m ≤ B * (n.choose k * 2 ^ k) ^ m := by
    calc A * (n.choose k).choose m
        ≤ ((2 ^ k) ^ m * (m.factorial * B)) * (n.choose k).choose m :=
          Nat.mul_le_mul_right _ hcount
      _ = (2 ^ k) ^ m * B * (m.factorial * (n.choose k).choose m) := by ring
      _ ≤ (2 ^ k) ^ m * B * (n.choose k) ^ m := Nat.mul_le_mul_left _ hdesc
      _ = B * (n.choose k * 2 ^ k) ^ m := by rw [mul_pow]; ring
  by_cases hD : (n.choose k).choose m = 0
  · -- no hypergraph with `m` edges: then no formula with distinct supports either
    have hB0 : B = 0 := by
      rw [hBdef, card_eq_zero, filter_eq_empty_iff]
      intro E hE
      have : HK.card = 0 := by
        rw [hHK, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]; exact hD
      rw [card_eq_zero] at this
      rw [this] at hE
      simp at hE
    have hA0 : A = 0 := by
      have := hcount
      rw [hB0] at this
      simpa using this
    rw [hA0, hB0]
    simp
  · have hDpos : (0 : ℝ) < ((n.choose k).choose m : ℕ) := by
      exact_mod_cast Nat.pos_of_ne_zero hD
    have hCpos : (0 : ℝ) < ((n.choose k * 2 ^ k) ^ m : ℕ) := by
      have hmC : m ≤ n.choose k := by
        by_contra hlt
        exact hD (Nat.choose_eq_zero_of_lt (not_le.mp hlt))
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0]; simp
      · have : 0 < n.choose k := lt_of_lt_of_le h0 hmC
        exact_mod_cast pow_pos (Nat.mul_pos this (pow_pos (by norm_num) k)) m
    rw [div_le_div_iff₀ hCpos hDpos]
    exact_mod_cast hnat

/-- Some order and some OBDD(∧) derivation in that order build `⋀ F`, clause by clause, with
every OBDD of at most `n (1 + n^K)` internal nodes. -/
def PolyCompileEvent (K : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∃ pos : Fin n → ℕ, Function.Injective pos ∧ ∃ P : ObddRDerivation (formulaOf w),
    (∀ j, P.ord j = pos) ∧ P.Builds ∧
    (∀ j, (∃ C ∈ formulaOf w, P.label j = {C}) ∨
      ∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ P.label j = P.label i₁ ∪ P.label i₂) ∧
    ∀ j, ((P.line j).N : ℝ) ≤ n * (1 + (n : ℝ) ^ K)

lemma two_pow_floor_le {K : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ((2 : ℝ) ^ ⌊K * Real.log n⌋₊) ≤ (n : ℝ) ^ (max K 0) := by
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : ((⌊K * Real.log n⌋₊ : ℕ) : ℝ) ≤ max K 0 * Real.log n := by
    by_cases h : 0 ≤ K * Real.log n
    · exact (Nat.floor_le h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog)
    · rw [Nat.floor_of_nonpos (le_of_not_ge h)]
      simp only [Nat.cast_zero]
      exact mul_nonneg (le_max_right _ _) hlog
  calc (2 : ℝ) ^ ⌊K * Real.log n⌋₊ ≤ (Real.exp 1) ^ ⌊K * Real.log n⌋₊ :=
        pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
    _ = Real.exp ((⌊K * Real.log n⌋₊ : ℕ) : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ Real.exp (max K 0 * Real.log n) := Real.exp_le_exp.mpr ht
    _ = (n : ℝ) ^ (max K 0) := by rw [Real.rpow_def_of_pos hn0, mul_comm]

/-- **Theorem `thm:threshold` (ii), for every signing, modulo the component bound in
`H_k(n,m)`.** For `k ≥ 3` and `α > 0`: if for some constant `K`, with probability tending to
`1`, every component of the uniformly random `k`-uniform hypergraph with `⌊α n⌋` edges has at
most `K ln n` vertices, then with probability tending to `1`, for every signing of the
supports, some order and some OBDD(∧) derivation in it build `⋀ F` with every OBDD of at most
`n (1 + n^{max K 0})` internal nodes. -/
theorem random_kcnf_poly_compile_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (hSPS : ∃ K : ℝ, Tendsto (fun n : ℕ =>
      Vendor.favg (fun E : HKM n ⌊α * n⌋₊ k =>
        if CompLe E.1 (K * Real.log n) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ K' : ℝ, Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (PolyCompileEvent K') w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨K, hK⟩ := hSPS
  obtain ⟨p1, p2, -, -, -, -, -, -⟩ := fixed_params hk
  have hβk : betaK k + 5 / 4 ≤ k := by rw [betaK]; linarith
  obtain ⟨hδ0, hδ1⟩ := expDelta_pos_le_one hα.le p1.le k
  refine ⟨max K 0, ?_⟩
  -- the support hypergraph has small components, with probability tending to 1
  have hE : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if CompLe (suppSet w) (K * Real.log n) then (0:ℝ) else 1)) atTop (nhds 0) := by
    have hg : Tendsto (fun n : ℕ => 32 * expA α (betaK k) k ^ 4 * betaK k / (n : ℝ) +
        Vendor.favg (fun E : HKM n ⌊α * n⌋₊ k =>
          if CompLe E.1 (K * Real.log n) then (0:ℝ) else 1)) atTop (nhds 0) := by
      have := (tendsto_const_div_atTop_nhds_zero_nat
        (32 * expA α (betaK k) k ^ 4 * betaK k)).add hK
      rwa [add_zero] at this
    refine squeeze_zero' (Eventually.of_forall fun n => Vendor.favg_nonneg fun w => by
      split_ifs <;> norm_num) (eventually_atTop.mpr
        ⟨k + 1 + ⌈2 / expDelta α (betaK k) k⌉₊, fun n hn => ?_⟩) hg
    have hkn : k ≤ n := by omega
    have hn0 : 0 < n := by omega
    have h2 : ((2 : ℕ) : ℝ) ≤ expDelta α (betaK k) k * n := by
      have h1 : 2 / expDelta α (betaK k) k ≤ n :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
          ⌈2 / expDelta α (betaK k) k⌉₊ ≤ n))
      rw [div_le_iff₀ hδ0] at h1
      push_cast
      linarith
    refine (prob_bad_le (K * Real.log n) p2).trans (add_le_add ?_ le_rfl)
    exact expFail_prob_le hα.le p1.le hβk hkn hn0 (Nat.floor_le (by positivity)) 2 h2
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) (⌈1 / α⌉₊ + 1) ?_ hE
  intro n hn w hw w' hw'
  have hn1 : 1 ≤ n := by omega
  have hm : 1 ≤ ⌊α * n⌋₊ := by
    apply Nat.le_floor
    have h1 : 1 / α ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈1 / α⌉₊ ≤ n))
    rw [div_le_iff₀ hα] at h1
    push_cast
    linarith
  have hne : (formulaOf w').Nonempty :=
    ⟨toClause (w' ⟨0, hm⟩), mem_formulaOf.mpr ⟨_, rfl⟩⟩
  have hc : CompLe ((formulaOf w').image Clause.vars) (⌊K * Real.log n⌋₊ : ℕ) := by
    rw [formulaOf_image_vars, hw'.suppSet_eq]
    intro c
    have h1 := hw c
    exact_mod_cast Nat.le_floor h1
  obtain ⟨pos, hpos, P, ho, hb, hst, hsz⟩ := poly_compile_of_compLe (formulaOf w') hne _ hc
  refine ⟨pos, hpos, P, ho, hb, hst, fun j => ?_⟩
  have h1 : ((P.line j).N : ℝ) ≤ n * (1 + (2 : ℝ) ^ ⌊K * Real.log n⌋₊) := by
    have := hsz j
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h2 := two_pow_floor_le (K := K) hn1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

/-- **Theorem `thm:threshold` (ii), modulo the component bound in `H_k(n,m)`.** -/
theorem random_kcnf_poly_compile (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (hSPS : ∃ K : ℝ, Tendsto (fun n : ℕ =>
      Vendor.favg (fun E : HKM n ⌊α * n⌋₊ k =>
        if CompLe E.1 (K * Real.log n) then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ K' : ℝ, Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if PolyCompileEvent K' w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨K', h⟩ := random_kcnf_poly_compile_allsigns k hk α hα hSPS
  exact ⟨K', whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun n _ w hw => hw w fun _ => rfl) h⟩

end SPS

end ObddLB
