/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.HallSat

/-!
# Implied clauses need large near-critical witnesses (paper Lemma R)

Let `F` be a family of proper clauses on exactly `k ≥ 2` variables each, in which every
subfamily of at most `t0` clauses has at least `β` times as many variables as clauses,
`β > k/2`.

* **`lemmaR`**: if `S ⊆ F` implies a clause `C ∈ F ∖ S`, then `S` contains `T` with
  `|T| ≥ t0` and `|vars T| ≤ |T| + k − 1`.

  Proof. Let `τ` falsify every literal of `C`. Delete the variables of `C` from the clauses of
  `S` that `τ` does not satisfy. If the shortened family met Hall's condition, `hall_sat` would
  give an assignment off `vars C` satisfying it, and with `τ` an assignment satisfying `S` and
  falsifying `C`. So some subfamily `T` has more clauses than shortened variables, hence
  `|vars (T ∪ {C})| ≤ |T| − 1 + k`. Expansion applied to `T ∪ {C}` (a set of `|T| + 1` clauses
  of `F`, because `C ∉ S`) is violated unless `|T| + 1 > t0`.

* **`dense_of_implies`** (Corollary R): if moreover `W ⊆ F` has density `> ρ`, where
  `0 ≤ ρ ≤ 1` and `ρ (t0 + k − 1) < t0`, then every `S ⊆ F` that implies `⋀ W` contains a
  subfamily of density `> ρ`. In particular every `S ⊆ F` equivalent to `F` does.

Nothing here is probabilistic, and satisfiability of `S` is not assumed.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- **Lemma R.** Under expansion at rate `β > k/2` up to `t0` clauses, a clause of `F`
implied by a subfamily `S` not containing it has a witness `T ⊆ S` with at least `t0` clauses
and at most `|T| + k − 1` variables. -/
theorem lemmaR {F : Finset (Clause α)} (k : ℕ) (hk2 : 2 ≤ k)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β : ℝ) (t0 : ℕ) (hβk : (k : ℝ) < 2 * β)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    {S : Finset (Clause α)} (hS : S ⊆ F) {C : Clause α} (hC : C ∈ F) (hCS : C ∉ S)
    (himp : ∀ z, CNFSat z S → C.Sat z) :
    ∃ T ⊆ S, t0 ≤ T.card ∧ (varsOf T).card + 1 ≤ T.card + k := by
  classical
  -- The clauses of `S` not satisfied by `τ`, shortened by deleting the variables of `C`.
  have hviol : ∃ W ⊆ S.filter (fun D => ∀ l ∈ D, l.1 ∈ C.vars → l ∈ C),
      (W.biUnion fun D => Clause.vars (D.filter fun l => l.1 ∉ C.vars)).card < W.card := by
    by_contra hno
    push Not at hno
    obtain ⟨σ, hσ⟩ := hall_sat (S.filter (fun D => ∀ l ∈ D, l.1 ∈ C.vars → l ∈ C))
      (fun D => D.filter fun l => l.1 ∉ C.vars) hno
    obtain ⟨z, hz⟩ : ∃ z : α → Bool, ∀ v, z v =
        if (v, true) ∈ C then false else if (v, false) ∈ C then true else σ v :=
      ⟨_, fun _ => rfl⟩
    have hzC : ¬ C.Sat z := by
      rintro ⟨⟨v, b⟩, hl, hsat⟩
      rw [hz] at hsat
      cases b with
      | true => rw [ite_eq_left hl] at hsat; exact Bool.false_ne_true hsat
      | false =>
        have hnt : (v, true) ∉ C := fun h => by
          have h2 := hproper C hC _ h _ hl rfl
          exact Bool.false_ne_true (congrArg Prod.snd h2).symm
        rw [ite_eq_right hnt, ite_eq_left hl] at hsat
        exact Bool.false_ne_true hsat.symm
    apply hzC
    apply himp
    intro D hD
    by_cases hD' : D ∈ S.filter (fun D => ∀ l ∈ D, l.1 ∈ C.vars → l ∈ C)
    · obtain ⟨l, hl, hsat⟩ := hσ D hD'
      rw [mem_filter] at hl
      have h1 : (l.1, true) ∉ C := fun h => hl.2 (mem_image.mpr ⟨_, h, rfl⟩)
      have h2 : (l.1, false) ∉ C := fun h => hl.2 (mem_image.mpr ⟨_, h, rfl⟩)
      refine ⟨l, hl.1, ?_⟩
      rw [hz, ite_eq_right h1, ite_eq_right h2]
      exact hsat
    · rw [mem_filter] at hD'
      push Not at hD'
      obtain ⟨⟨v, b⟩, hl, hv, hlC⟩ := hD' hD
      simp only [Clause.vars, mem_image] at hv
      obtain ⟨⟨v', b'⟩, hl', hvv⟩ := hv
      simp only at hvv
      subst hvv
      refine ⟨(v', b), hl, ?_⟩
      change z v' = b
      rw [hz]
      cases b with
      | true =>
        cases b' with
        | true => exact absurd hl' hlC
        | false => rw [ite_eq_right hlC, ite_eq_left hl']
      | false =>
        cases b' with
        | true => rw [ite_eq_left hl']
        | false => exact absurd hl' hlC
  obtain ⟨W, hW, hlt⟩ := hviol
  have hWS : W ⊆ S := hW.trans (filter_subset _ _)
  have hsub : varsOf (insert C W) ⊆
      (W.biUnion fun D => Clause.vars (D.filter fun l => l.1 ∉ C.vars)) ∪ C.vars := by
    intro v hv
    simp only [varsOf, mem_biUnion, mem_insert] at hv
    obtain ⟨D, hD, hvD⟩ := hv
    rcases hD with rfl | hD
    · exact mem_union_right _ hvD
    · by_cases hvC : v ∈ C.vars
      · exact mem_union_right _ hvC
      · apply mem_union_left
        rw [mem_biUnion]
        refine ⟨D, hD, ?_⟩
        simp only [Clause.vars, mem_image] at hvD ⊢
        obtain ⟨l, hl, hlv⟩ := hvD
        refine ⟨l, mem_filter.mpr ⟨hl, ?_⟩, hlv⟩
        rw [hlv]
        simpa only [Clause.vars, mem_image] using hvC
  have hcardU : (varsOf (insert C W)).card ≤
      (W.biUnion fun D => Clause.vars (D.filter fun l => l.1 ∉ C.vars)).card + k :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (by rw [hk C hC]))
  have hmono : varsOf W ⊆ varsOf (insert C W) :=
    biUnion_subset_biUnion_of_subset_left _ (subset_insert _ _)
  have hmc := card_le_card hmono
  refine ⟨W, hWS, ?_, by omega⟩
  by_contra hlt0
  push Not at hlt0
  have hCW : C ∉ W := fun h => hCS (hWS h)
  have hc : (insert C W).card = W.card + 1 := card_insert_of_notMem hCW
  have hins : insert C W ⊆ F := insert_subset hC (hWS.trans hS)
  have he := hexp _ hins (by rw [hc]; omega)
  rw [hc] at he
  push_cast at he
  have h1 : ((varsOf (insert C W)).card : ℝ) + 1 ≤ W.card + k := by
    exact_mod_cast (by omega : (varsOf (insert C W)).card + 1 ≤ W.card + k)
  have hW1 : (1 : ℝ) ≤ W.card := by exact_mod_cast (by omega : 1 ≤ W.card)
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ β - 1)
    (by linarith : (0 : ℝ) ≤ (W.card : ℝ) - 1)]

/-- **Corollary R.** Under the hypotheses of Lemma R, let `W ⊆ F` have density `> ρ`, where
`0 ≤ ρ ≤ 1` and `ρ (t0 + k − 1) < t0`. Then every `S ⊆ F` that implies `⋀ W` contains a
subfamily of density `> ρ`. -/
theorem dense_of_implies {F : Finset (Clause α)} (k : ℕ) (hk2 : 2 ≤ k)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β : ℝ) (t0 : ℕ) (hβk : (k : ℝ) < 2 * β)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρt : ρ * ((t0 : ℝ) + k - 1) < t0)
    {S W : Finset (Clause α)} (hS : S ⊆ F) (hW : W ⊆ F)
    (hWd : ρ * ((varsOf W).card : ℝ) < W.card)
    (himp : ∀ z, CNFSat z S → CNFSat z W) :
    ∃ W' ⊆ S, ρ * ((varsOf W').card : ℝ) < W'.card := by
  by_cases h : W ⊆ S
  · exact ⟨W, h, hWd⟩
  · obtain ⟨C, hCW, hCS⟩ := not_subset.mp h
    obtain ⟨T, hT, ht, hv⟩ := lemmaR k hk2 hproper hk β t0 hβk hexp hS (hW hCW) hCS
      (fun z hz => himp z hz C hCW)
    refine ⟨T, hT, ?_⟩
    have hv' : ((varsOf T).card : ℝ) ≤ T.card + k - 1 := by
      have : ((varsOf T).card : ℝ) + 1 ≤ T.card + k := by exact_mod_cast hv
      linarith
    have ht' : (t0 : ℝ) ≤ T.card := by exact_mod_cast ht
    have h1 := mul_le_mul_of_nonneg_left hv' hρ0
    have h2 := mul_le_mul_of_nonneg_right hρ1 (by linarith : (0 : ℝ) ≤ (T.card : ℝ) - t0)
    nlinarith

end ObddLB
