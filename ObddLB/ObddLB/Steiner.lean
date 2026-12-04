/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# A Steiner-type count

A vertex set `M` that is connected through walks inside `M` contains at least
two terminals, pairwise at walk-distance `≥ 2R+1`. Then `M` has at least `R`
non-terminal vertices per terminal: the radius-`R` balls around the terminals
are disjoint, and each contains `R` vertices of `M` at distances `1, …, R`.
-/

open Finset

namespace ObddLB

/-- Distance from `s` grows by at most one along an edge. -/
lemma dist_adj_le {V : Type*} {G : SimpleGraph V} {s v w : V} (hr : G.Reachable s v)
    (h : G.Adj v w) : G.dist s w ≤ G.dist s v + 1 := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have := SimpleGraph.dist_le (p.concat h)
  rw [SimpleGraph.Walk.length_concat, hp] at this
  exact this

/-- Intermediate values of the distance from `s` along a walk. -/
lemma exists_support_dist_eq {V : Type*} {G : SimpleGraph V} (s : V) :
    ∀ {u w : V} (p : G.Walk u w), G.Reachable s u → ∀ j : ℕ, G.dist s u ≤ j →
      j ≤ G.dist s w → ∃ v ∈ p.support, G.Reachable s v ∧ G.dist s v = j := by
  intro u w p
  induction p with
  | nil =>
    intro hr j h1 h2
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, hr, le_antisymm h1 h2⟩
  | @cons a b c h q ih =>
    intro hr j h1 h2
    by_cases hj : j ≤ G.dist s a
    · exact ⟨a, SimpleGraph.Walk.start_mem_support _, hr, le_antisymm h1 hj⟩
    · rw [not_le] at hj
      have hb : G.dist s b ≤ j := by
        have := dist_adj_le hr h
        omega
      obtain ⟨v, hv, hrv, hdv⟩ := ih (hr.trans h.reachable) j hb h2
      exact ⟨v, by simp [hv], hrv, hdv⟩

theorem steiner {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M T : Finset V) (hTM : T ⊆ M)
    (hconn : ∀ u ∈ M, ∀ w ∈ M, ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ M)
    (R : ℕ) (hsep : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → ∀ p : G.Walk s s', 2 * R + 1 ≤ p.length)
    (h2 : 2 ≤ T.card) : R * T.card ≤ (M \ T).card := by
  classical
  set B : V → Finset V := fun s =>
    M.filter (fun v => G.Reachable s v ∧ 1 ≤ G.dist s v ∧ G.dist s v ≤ R) with hB
  -- (a) each ball has at least `R` elements
  have hA : ∀ s ∈ T, R ≤ (B s).card := by
    intro s hs
    obtain ⟨s', hs', hne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) s
    obtain ⟨p, hpM⟩ := hconn s (hTM hs) s' (hTM hs')
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have hd : 2 * R + 1 ≤ G.dist s s' := hq ▸ hsep s hs s' hs' hne.symm q
    have hsub : Finset.Icc 1 R ⊆ (B s).image (G.dist s) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      obtain ⟨v, hv, hrv, hdv⟩ :=
        exists_support_dist_eq s p (SimpleGraph.Reachable.refl s) j
          (by simp) (by omega)
      rw [Finset.mem_image]
      refine ⟨v, ?_, hdv⟩
      simp only [hB, Finset.mem_filter]
      exact ⟨hpM v hv, hrv, by omega, by omega⟩
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    exact (by omega : R ≤ R + 1 - 1).trans (this.trans Finset.card_image_le)
  -- (b), (c): the balls avoid `T` and are pairwise disjoint
  have hsubset : T.biUnion B ⊆ M \ T := by
    intro v hv
    rw [Finset.mem_biUnion] at hv
    obtain ⟨s, hs, hvB⟩ := hv
    simp only [hB, Finset.mem_filter] at hvB
    obtain ⟨hvM, hrv, h1, h2⟩ := hvB
    rw [Finset.mem_sdiff]
    refine ⟨hvM, fun hvT => ?_⟩
    by_cases hsv : s = v
    · subst hsv
      simp at h1
    · obtain ⟨q, hq⟩ := hrv.exists_walk_length_eq_dist
      have := hsep s hs v hvT hsv q
      omega
  have hdisj : (T : Set V).PairwiseDisjoint B := by
    intro s hs t ht hst
    rw [Function.onFun, Finset.disjoint_left]
    intro v hvs hvt
    simp only [hB, Finset.mem_filter] at hvs hvt
    obtain ⟨p, hp⟩ := hvs.2.1.exists_walk_length_eq_dist
    obtain ⟨q, hq⟩ := hvt.2.1.exists_walk_length_eq_dist
    have := hsep s hs t ht hst (p.append q.reverse)
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at this
    omega
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_biUnion hdisj] at hcard
  have hsum : ∑ _s ∈ T, R ≤ ∑ s ∈ T, (B s).card := Finset.sum_le_sum hA
  rw [Finset.sum_const, smul_eq_mul] at hsum
  rw [mul_comm]
  exact hsum.trans hcard

end ObddLB
