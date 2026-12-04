/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# Lemma B: dense clause families are crossing-rich in every order

Suppose every variable set of size `≤ b` contains at most `lam·|V|` clauses of
`T`, and `|T| ≥ ρ·|vars T|` with `lam < ρ`. Then for every injective position map
`pos`, some threshold cut `{v | pos v < k}` is crossed by at least `(ρ − lam)·b`
clauses of `T`.

Proof: cut the `pos`-order of `vars T` into consecutive blocks of `b` variables.
Local sparsity bounds the clauses inside blocks by `lam·N`, so at least
`(ρ − lam)·N` clauses cross one of the fewer than `N/b` block boundaries. Then
average.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

private lemma castSum_aux {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ((∑ i ∈ s, f i : ℕ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.cast_add, ih]

private lemma mulSum_aux {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → ℝ) :
    ∑ i ∈ s, c * f i = c * ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mul_add]

open Classical in
theorem lemmaB (T : Finset (Clause α)) (pos : α → ℕ) (hpos : Set.InjOn pos (varsOf T))
    (b : ℕ) (hb : 1 ≤ b) (lam ρ : ℝ) (hlam : lam < ρ)
    (hLS : ∀ V : Finset α, V.card ≤ b →
      ((T.filter fun C => C.vars ⊆ V).card : ℝ) ≤ lam * V.card)
    (hdense : ρ * (varsOf T).card ≤ T.card) (hT : T.Nonempty) :
    ∃ k : ℕ, (ρ - lam) * b ≤ ((T.filter fun C => Crosses (fun v => pos v < k) C).card : ℝ) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset α, S = varsOf T := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = S.card := ⟨_, rfl⟩
  have hb0 : 0 < b := hb
  -- rank in the `pos`-order
  obtain ⟨rank, hrank⟩ : ∃ rank : α → ℕ,
      rank = fun v => (S.filter fun u => pos u < pos v).card := ⟨_, rfl⟩
  have rank_lt_iff : ∀ v ∈ S, ∀ w ∈ S, rank v < rank w ↔ pos v < pos w := by
    intro v hv w hw
    constructor
    · intro h
      by_contra h'
      replace h' := not_lt.1 h'
      have : rank w ≤ rank v := by
        rw [hrank]
        apply Finset.card_le_card
        intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_of_lt_of_le hu.2 h'⟩
      omega
    · intro h
      rw [hrank]
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨v, Finset.mem_filter.2 ⟨hv, h⟩, by simp⟩
      · intro u hu
        simp only [Finset.mem_filter] at hu ⊢
        exact ⟨hu.1, lt_trans hu.2 h⟩
  have rank_inj : Set.InjOn rank S := by
    intro v hv w hw h
    apply hpos (hS ▸ hv) (hS ▸ hw)
    rcases lt_trichotomy (pos v) (pos w) with h1 | h1 | h1
    · have := (rank_lt_iff v hv w hw).2 h1; omega
    · exact h1
    · have := (rank_lt_iff w hw v hv).2 h1; omega
  have rank_lt_N : ∀ v ∈ S, rank v < N := by
    intro v hv
    rw [hrank, hN]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
    exact ⟨v, hv, by simp⟩
  -- blocks
  obtain ⟨blk, hblk⟩ : ∃ blk : α → ℕ, blk = fun v => rank v / b := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Finset α, V = fun j => S.filter fun v => blk v = j := ⟨_, rfl⟩
  have blk_lt_N : ∀ v ∈ S, blk v < N := by
    intro v hv
    rw [hblk]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (rank_lt_N v hv)
  have hVcard : ∀ j, (V j).card ≤ b := by
    intro j
    have : (V j).card ≤ (Finset.Ico (j * b) (j * b + b)).card := by
      apply Finset.card_le_card_of_injOn rank
      · intro v hv
        have hv' : v ∈ V j := by simpa using hv
        rw [hV, Finset.mem_filter, hblk] at hv'
        obtain ⟨_, hvj⟩ := hv'
        have h1 : j * b ≤ rank v := (Nat.le_div_iff_mul_le hb0).1 (le_of_eq hvj.symm)
        have h2 : rank v < (j + 1) * b :=
          (Nat.div_lt_iff_lt_mul hb0).1 (by simp only at hvj; omega)
        have h3 : (j + 1) * b = j * b + b := Nat.succ_mul j b
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega
      · apply rank_inj.mono
        intro v hv
        have hv' : v ∈ V j := by simpa using hv
        rw [hV, Finset.mem_filter] at hv'
        exact hv'.1
    simpa using this
  have hVsum : ∑ j ∈ Finset.range (N + 1), (V j).card = N := by
    rw [hV, hN]
    symm
    apply Finset.card_eq_sum_card_fiberwise
    intro v hv
    have := blk_lt_N v (Finset.mem_coe.1 hv)
    rw [Finset.mem_coe, Finset.mem_range]
    omega
  -- cuts
  obtain ⟨kc, hkc⟩ : ∃ kc : ℕ → ℕ,
      kc = fun j => (S.filter fun v => blk v ≤ j).sup fun v => pos v + 1 := ⟨_, rfl⟩
  have hk1 : ∀ j, ∀ v ∈ S, blk v ≤ j → pos v < kc j := by
    intro j v hv h
    have hmem : v ∈ S.filter fun v => blk v ≤ j := Finset.mem_filter.2 ⟨hv, h⟩
    have := Finset.le_sup (f := fun v => pos v + 1) hmem
    rw [hkc]
    simp only at this ⊢
    omega
  have hk2 : ∀ j, ∀ w ∈ S, j < blk w → ¬ pos w < kc j := by
    intro j w hw h
    rw [not_lt, hkc]
    apply Finset.sup_le
    intro v hv
    rw [Finset.mem_filter] at hv
    have hrvw : rank v < rank w := by
      by_contra hc
      replace hc := not_lt.1 hc
      have : rank w / b ≤ rank v / b := Nat.div_le_div_right hc
      rw [hblk] at hv h
      simp only at hv h
      omega
    have := (rank_lt_iff v hv.1 w hw).1 hrvw
    omega
  -- clauses lie inside `S`
  have hsub : ∀ C ∈ T, C.vars ⊆ S := by
    intro C hC
    rw [hS]
    exact Finset.subset_biUnion_of_mem Clause.vars hC
  -- inside blocks
  set P : Clause α → Prop := fun C => ∃ j ∈ Finset.range (N + 1), C.vars ⊆ V j with hP
  have hI : ((T.filter P).card : ℝ) ≤ lam * N := by
    have h1 : T.filter P ⊆ (Finset.range (N + 1)).biUnion
        (fun j => T.filter fun C => C.vars ⊆ V j) := by
      intro C hC
      rw [Finset.mem_filter] at hC
      obtain ⟨j, hj, hCj⟩ := hC.2
      exact Finset.mem_biUnion.2 ⟨j, hj, Finset.mem_filter.2 ⟨hC.1, hCj⟩⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le)
    calc ((T.filter P).card : ℝ)
        ≤ ((∑ j ∈ Finset.range (N + 1), (T.filter fun C => C.vars ⊆ V j).card : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = ∑ j ∈ Finset.range (N + 1), ((T.filter fun C => C.vars ⊆ V j).card : ℝ) :=
          castSum_aux _ _
      _ ≤ ∑ j ∈ Finset.range (N + 1), lam * ((V j).card : ℝ) :=
          Finset.sum_le_sum fun j _ => hLS (V j) (hVcard j)
      _ = lam * N := by
          rw [mulSum_aux]
          congr 1
          rw [← castSum_aux, hVsum]
  -- crossing
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (N - 1) / b := ⟨_, rfl⟩
  have hX : ((T.filter fun C => ¬ P C).card : ℝ) ≤
      ∑ j ∈ Finset.range m, ((T.filter fun C => Crosses (fun v => pos v < kc j) C).card : ℝ) := by
    have h1 : T.filter (fun C => ¬ P C) ⊆ (Finset.range m).biUnion
        (fun j => T.filter fun C => Crosses (fun v => pos v < kc j) C) := by
      intro C hC
      rw [Finset.mem_filter] at hC
      obtain ⟨hCT, hnP⟩ := hC
      have hCS := hsub C hCT
      have hne : C.vars.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        apply hnP
        refine ⟨0, by simp, ?_⟩
        rw [he]
        exact Finset.empty_subset _
      obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image C.vars blk hne
      have huS := hCS hu
      have hnot : ¬ C.vars ⊆ V (blk u) := by
        intro hc
        apply hnP
        refine ⟨blk u, ?_, hc⟩
        have := blk_lt_N u huS
        rw [Finset.mem_range]
        omega
      rw [Finset.not_subset] at hnot
      obtain ⟨w, hw, hwV⟩ := hnot
      have hwS := hCS hw
      have hne' : blk w ≠ blk u := by
        intro h
        apply hwV
        rw [hV, Finset.mem_filter]
        exact ⟨hwS, h⟩
      have hlt : blk u < blk w := lt_of_le_of_ne (hmin w hw) (Ne.symm hne')
      have hwm : blk w ≤ m := by
        have := rank_lt_N w hwS
        rw [hm, hblk]
        exact Nat.div_le_div_right (by omega)
      refine Finset.mem_biUnion.2 ⟨blk u, Finset.mem_range.2 (by omega), ?_⟩
      refine Finset.mem_filter.2 ⟨hCT, ⟨u, hu, hk1 _ u huS le_rfl⟩, ⟨w, hw, hk2 _ w hwS hlt⟩⟩
    have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le)
    calc ((T.filter fun C => ¬ P C).card : ℝ)
        ≤ ((∑ j ∈ Finset.range m,
            (T.filter fun C => Crosses (fun v => pos v < kc j) C).card : ℕ) : ℝ) := by
          exact_mod_cast h2
      _ = _ := castSum_aux _ _
  have hsplit : ((T.filter P).card : ℝ) + ((T.filter fun C => ¬ P C).card : ℝ) = T.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) P
  have hTpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have hdense' : ρ * N ≤ T.card := by rw [hN, hS]; exact hdense
  -- averaging
  by_contra hcon
  have hcon : ∀ k : ℕ, ((T.filter fun C => Crosses (fun v => pos v < k) C).card : ℝ) <
      (ρ - lam) * b := fun k => not_le.1 fun h => hcon ⟨k, h⟩
  have hsum : ∑ j ∈ Finset.range m,
      ((T.filter fun C => Crosses (fun v => pos v < kc j) C).card : ℝ) ≤ m * ((ρ - lam) * b) := by
    calc _ ≤ ∑ j ∈ Finset.range m, (ρ - lam) * (b : ℝ) :=
          Finset.sum_le_sum fun j _ => le_of_lt (hcon (kc j))
      _ = m * ((ρ - lam) * b) := by simp
  have hmb : m * b ≤ N - 1 := by rw [hm]; exact Nat.div_mul_le_self _ _
  have hrl : 0 < ρ - lam := by linarith
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have hm0 : m = 0 := by rw [hm, h0]; simp
    have hN0 : (N : ℝ) = 0 := by rw [h0]; simp
    rw [hm0, Finset.range_zero, Finset.sum_empty] at hX
    rw [hN0, mul_zero] at hI
    linarith
  · have hmbR : (m : ℝ) * b + 1 ≤ N := by
      have : m * b + 1 ≤ N := by omega
      exact_mod_cast this
    have : (ρ - lam) * ((m : ℝ) * b + 1) ≤ (ρ - lam) * N :=
      mul_le_mul_of_nonneg_left hmbR hrl.le
    nlinarith

end ObddLB
