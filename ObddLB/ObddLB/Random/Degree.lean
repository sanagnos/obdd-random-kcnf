/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Expansion
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Event 2: few heavy incidences (first moment over meeting sets)

`heavyInc w d0 = Σ_{v : degW v > d0} degW v`. If `heavyInc w d0 > x n`, then some set `V`
of `s = ⌈x n/(d0+1)⌉₊` variables is met by at least `j = ⌈x n/k⌉₊` clauses
(`meetEvent_of_heavyInc`): take `s` heavy variables if there are that many (their degrees
sum to `≥ s(d0+1) ≥ x n`), otherwise pad the heavy set; a clause meets at most `k`
variables of `V`. A fixed clause meets a fixed `V` with probability `≤ k|V|/n`
(`prob_meet_le`), so `P(heavyInc > x n) ≤ C(n,s) C(m,j) (ks/n)^j`
(`meetEvent_prob_le`), which is `≤ exp(x n (2 log a/D + log r/k))` with
`D = d0+1`, `a = eD/x`, `r = 2eαk²/D` (`meet_bound_exp`).
-/

open Finset

namespace ObddLB

variable {n k m : ℕ}

/-- `P(v ∈ support) ≤ k/n`. -/
lemma prob_mem_support_le (hkn : k ≤ n) (hn : 0 < n) (v : Fin n) :
    Vendor.favg (fun c : Vendor.Clause n k => if v ∈ c.1.1 then (1:ℝ) else 0) ≤ k / n := by
  have := Vendor.clause_nonempty n k hkn
  have h1 : (fun c : Vendor.Clause n k => if v ∈ c.1.1 then (1:ℝ) else 0) =
      fun c => (fun _ => (1:ℝ)) c - (fun c : Vendor.Clause n k =>
        if c.1.1 ⊆ univ.erase v then (1:ℝ) else 0) c := by
    funext c
    have hiff : c.1.1 ⊆ univ.erase v ↔ v ∉ c.1.1 := by
      constructor
      · intro h hv
        exact (mem_erase.mp (h hv)).1 rfl
      · intro h x hx
        exact mem_erase.mpr ⟨fun e => h (e ▸ hx), mem_univ _⟩
    by_cases hv : v ∈ c.1.1
    · have : ¬ c.1.1 ⊆ univ.erase v := fun h => (hiff.mp h) hv
      simp [hv, this]
    · have : c.1.1 ⊆ univ.erase v := hiff.mpr hv
      simp [hv, this]
  rw [h1, Vendor.favg_sub, Vendor.favg_const, Vendor.containing_support_probability]
  have hcard : (univ.erase v).card = n - 1 := by simp
  rw [hcard]
  have hid := Nat.choose_mul_succ_eq (n - 1) k
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at hid
  have hpos : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hidr : ((n - 1).choose k : ℝ) * n = (n.choose k : ℝ) * ((n : ℝ) - k) := by
    have := congrArg (fun z : ℕ => (z : ℝ)) hid
    push_cast [Nat.cast_sub hkn] at this
    exact this
  have : ((n - 1).choose k : ℝ) / (n.choose k) = ((n : ℝ) - k) / n := by
    rw [div_eq_div_iff hpos.ne' hn'.ne']
    linarith
  rw [this]
  apply le_of_eq
  field_simp
  ring

/-- `P(support meets V) ≤ k|V|/n`. -/
lemma prob_meet_le (hkn : k ≤ n) (hn : 0 < n) (V : Finset (Fin n)) :
    Vendor.favg (fun c : Vendor.Clause n k => if (c.1.1 ∩ V).Nonempty then (1:ℝ) else 0) ≤
      V.card * k / n := by
  have hpt : ∀ c : Vendor.Clause n k, (if (c.1.1 ∩ V).Nonempty then (1:ℝ) else 0) ≤
      ∑ v ∈ V, (if v ∈ c.1.1 then (1:ℝ) else 0) := by
    intro c
    split_ifs with h
    · obtain ⟨v, hv⟩ := h
      rw [mem_inter] at hv
      calc (1:ℝ) = (if v ∈ c.1.1 then (1:ℝ) else 0) := by simp [hv.1]
        _ ≤ ∑ v ∈ V, (if v ∈ c.1.1 then (1:ℝ) else 0) :=
          single_le_sum (f := fun v => if v ∈ c.1.1 then (1:ℝ) else 0)
            (fun v _ => by split_ifs <;> norm_num) hv.2
    · exact sum_nonneg fun v _ => by split_ifs <;> norm_num
  refine (Vendor.favg_mono hpt).trans ?_
  rw [Vendor.favg_sum]
  calc ∑ v ∈ V, Vendor.favg (fun c : Vendor.Clause n k => if v ∈ c.1.1 then (1:ℝ) else 0)
      ≤ ∑ _v ∈ V, (k : ℝ) / n := sum_le_sum fun v _ => prob_mem_support_le hkn hn v
    _ = V.card * k / n := by rw [sum_const, nsmul_eq_mul]; ring

/-- Some `s`-set of variables is met by at least `j` clauses. -/
def MeetEvent (s j : ℕ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∃ V : Finset (Fin n), V.card = s ∧
    j ≤ (univ.filter fun i => ((w i).1.1 ∩ V).Nonempty).card

open Classical in
lemma meetEvent_prob_le (hkn : k ≤ n) (hn : 0 < n) (s j : ℕ) :
    Vendor.favg (fun w : Fin m → Vendor.Clause n k => if MeetEvent s j w then (1:ℝ) else 0) ≤
      (n.choose s : ℝ) * (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j := by
  have := Vendor.clause_nonempty n k hkn
  have hnn : ∀ (w : Fin m → Vendor.Clause n k) (V : Finset (Fin n)) (J : Finset (Fin m)),
      0 ≤ ∏ i ∈ J, (if ((w i).1.1 ∩ V).Nonempty then (1:ℝ) else 0) :=
    fun w V J => prod_nonneg fun i _ => by split_ifs <;> norm_num
  have hpt : ∀ w : Fin m → Vendor.Clause n k, (if MeetEvent s j w then (1:ℝ) else 0) ≤
      ∑ V ∈ (univ : Finset (Fin n)).powersetCard s, ∑ J ∈ (univ : Finset (Fin m)).powersetCard j,
        ∏ i ∈ J, (if ((w i).1.1 ∩ V).Nonempty then (1:ℝ) else 0) := by
    intro w
    by_cases h : MeetEvent s j w
    · rw [ite_eq_left h]
      obtain ⟨V, hVc, hj⟩ := h
      obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hj
      have hone : ∏ i ∈ J, (if ((w i).1.1 ∩ V).Nonempty then (1:ℝ) else 0) = 1 :=
        prod_eq_one fun i hi => by rw [ite_eq_left (mem_filter.mp (hJ hi)).2]
      calc (1:ℝ) = _ := hone.symm
        _ ≤ ∑ J' ∈ (univ : Finset (Fin m)).powersetCard j,
              ∏ i ∈ J', (if ((w i).1.1 ∩ V).Nonempty then (1:ℝ) else 0) :=
            single_le_sum (fun J' _ => hnn w V J') (by simp [hJc])
        _ ≤ _ := single_le_sum (f := fun V' => ∑ J' ∈ (univ : Finset (Fin m)).powersetCard j,
              ∏ i ∈ J', (if ((w i).1.1 ∩ V').Nonempty then (1:ℝ) else 0))
            (fun V' _ => sum_nonneg fun J' _ => hnn w V' J') (by simp [hVc])
    · rw [ite_eq_right h]
      exact sum_nonneg fun V _ => sum_nonneg fun J _ => hnn w V J
  refine (Vendor.favg_mono hpt).trans ?_
  rw [Vendor.favg_sum]
  calc _ ≤ ∑ _V ∈ (univ : Finset (Fin n)).powersetCard s,
        (m.choose j : ℝ) * ((s : ℝ) * k / n) ^ j := by
        apply sum_le_sum
        intro V hV
        rw [Vendor.favg_sum]
        have hVc := (mem_powersetCard.mp hV).2
        calc _ ≤ ∑ _J ∈ (univ : Finset (Fin m)).powersetCard j, ((s : ℝ) * k / n) ^ j := by
              apply sum_le_sum
              intro J hJ
              rw [Vendor.favg_pi_on J (fun c : Vendor.Clause n k =>
                if (c.1.1 ∩ V).Nonempty then (1:ℝ) else 0), (mem_powersetCard.mp hJ).2]
              apply pow_le_pow_left₀ (Vendor.favg_nonneg fun _ => by split_ifs <;> norm_num)
              have := prob_meet_le hkn hn V
              rw [hVc] at this
              exact this
          _ = _ := by simp
    _ = _ := by simp [mul_assoc]

/-- A clause meets `V` in at most `k` variables, so `Σ_{v∈V} degW v ≤ k · #(clauses meeting V)`. -/
lemma sum_degW_le (w : Fin m → Vendor.Clause n k) (V : Finset (Fin n)) :
    ∑ v ∈ V, degW w v ≤ k * (univ.filter fun i => ((w i).1.1 ∩ V).Nonempty).card := by
  have hdc := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := V) (t := (univ : Finset (Fin m))) (fun v i => v ∈ (w i).1.1)
  unfold degW
  simp only [bipartiteAbove, bipartiteBelow] at hdc
  rw [hdc]
  calc ∑ i, (V.filter fun v => v ∈ (w i).1.1).card
      ≤ ∑ i, (if ((w i).1.1 ∩ V).Nonempty then k else 0) := by
        apply sum_le_sum
        intro i _
        split_ifs with h
        · calc (V.filter fun v => v ∈ (w i).1.1).card ≤ (w i).1.1.card :=
                card_le_card fun v hv => (mem_filter.mp hv).2
            _ = k := (w i).1.2
        · apply le_of_eq
          rw [card_eq_zero, filter_eq_empty_iff]
          intro v hv hvi
          exact h ⟨v, mem_inter.mpr ⟨hvi, hv⟩⟩
    _ = k * (univ.filter fun i => ((w i).1.1 ∩ V).Nonempty).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]

/-- Many heavy incidences force a meeting set. -/
lemma meetEvent_of_heavyInc (hk : 0 < k) (w : Fin m → Vendor.Clause n k) (d0 : ℕ) (x : ℝ)
    (s : ℕ) (hs : s ≤ n) (hsx : x * n / (d0 + 1) ≤ s)
    (h : x * n < heavyInc w d0) : MeetEvent s ⌈x * n / k⌉₊ w := by
  set H := univ.filter (fun v => d0 < degW w v)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hV : ∃ V : Finset (Fin n), V.card = s ∧ x * n ≤ ∑ v ∈ V, (degW w v : ℝ) := by
    by_cases hHs : s ≤ H.card
    · obtain ⟨V, hVH, hVc⟩ := exists_subset_card_eq hHs
      refine ⟨V, hVc, ?_⟩
      have h1 : ∑ _v ∈ V, ((d0 : ℝ) + 1) ≤ ∑ v ∈ V, (degW w v : ℝ) := by
        apply sum_le_sum
        intro v hv
        have := (mem_filter.mp (hVH hv)).2
        exact_mod_cast this
      rw [sum_const, nsmul_eq_mul, hVc] at h1
      have hD : (0 : ℝ) < d0 + 1 := by positivity
      rw [div_le_iff₀ hD] at hsx
      linarith
    · obtain ⟨V, hHV, hVc⟩ := exists_superset_card_eq (s := H) (n := s) (by omega)
        (by simpa using hs)
      refine ⟨V, hVc, h.le.trans ?_⟩
      unfold heavyInc
      push_cast
      exact sum_le_sum_of_subset_of_nonneg hHV fun _ _ _ => Nat.cast_nonneg _
  obtain ⟨V, hVc, hVx⟩ := hV
  refine ⟨V, hVc, Nat.ceil_le.mpr ?_⟩
  have h2 := sum_degW_le w V
  have h3 : (∑ v ∈ V, (degW w v : ℝ)) ≤
      k * ((univ.filter fun i => ((w i).1.1 ∩ V).Nonempty).card : ℝ) := by
    exact_mod_cast h2
  rw [div_le_iff₀ hk']
  linarith

end ObddLB
