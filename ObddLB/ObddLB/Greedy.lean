/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# Separated crossing sets: the measure `ν`, subadditivity, and the greedy bound

* `Near S D C C'`: some walk of length `< D` joins `C` to `C'` in the clause graph of `S`.
* `SepIn S D Q`: distinct members of `Q` are not `Near S D`, so every walk between
  them in `graphOf S` has length `≥ D`.
* `ball F r C`: the clauses of `F` joined to `C` by a walk of length `≤ r` in `graphOf F`.
* `nu S R pos`: the maximum, over threshold cuts `{v | pos v < k0}`, of the largest
  set of `S`-clauses that cross the cut and are pairwise `(2R+1)`-separated in `graphOf S`.

Main facts: `nu` is subadditive under union (`nu_union_le`), it is `≤ 1` on a
singleton (`nu_singleton_le`), and the greedy lower bound (`greedy`) holds.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- `C` and `C'` are joined by a walk of length `< D` in the clause graph of `S`. -/
def Near (S : Finset (Clause α)) (D : ℕ) (C C' : Clause α) : Prop :=
  ∃ (hC : C ∈ S) (hC' : C' ∈ S) (p : (graphOf S).Walk ⟨C, hC⟩ ⟨C', hC'⟩), p.length < D

/-- Distinct members of `Q` are at walk-distance `≥ D` in the clause graph of `S`. -/
def SepIn (S : Finset (Clause α)) (D : ℕ) (Q : Finset (Clause α)) : Prop :=
  ∀ C ∈ Q, ∀ C' ∈ Q, C ≠ C' → ¬ Near S D C C'

/-- The radius-`r` ball around `C` in the clause graph of `F`. -/
noncomputable def ball (F : Finset (Clause α)) (r : ℕ) (C : Clause α) : Finset (Clause α) := by
  classical exact F.filter (Near F (r + 1) C)

lemma mem_ball {F : Finset (Clause α)} {r : ℕ} {C D : Clause α} :
    D ∈ ball F r C ↔ D ∈ F ∧ Near F (r + 1) C D := by
  classical
  unfold ball
  rw [mem_filter]

/-- A walk in a smaller clause graph is a walk in a bigger one, of the same length. -/
lemma Near.mono {S S' : Finset (Clause α)} (h : S ⊆ S') {D : ℕ} {C C' : Clause α}
    (hn : Near S D C C') : Near S' D C C' := by
  obtain ⟨hC, hC', p, hp⟩ := hn
  have hss : (S : Set (Clause α)) ≤ (S' : Set (Clause α)) := coe_subset.mpr h
  refine ⟨h hC, h hC',
    (p.map ((clauseGraph α).induceHomOfLE hss).toHom).copy (Subtype.ext rfl) (Subtype.ext rfl),
    ?_⟩
  rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]
  exact hp

lemma Near.symm {S : Finset (Clause α)} {D : ℕ} {C C' : Clause α} (hn : Near S D C C') :
    Near S D C' C := by
  obtain ⟨hC, hC', p, hp⟩ := hn
  exact ⟨hC', hC, p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hp⟩

lemma SepIn.mono {S S' Q : Finset (Clause α)} {D : ℕ} (h : S ⊆ S') (hQ : SepIn S' D Q) :
    SepIn S D Q :=
  fun C hC C' hC' hne hn => hQ C hC C' hC' hne (hn.mono h)

lemma SepIn.subset {S Q Q' : Finset (Clause α)} {D : ℕ} (h : Q' ⊆ Q) (hQ : SepIn S D Q) :
    SepIn S D Q' :=
  fun C hC C' hC' hne => hQ C (h hC) C' (h hC') hne

lemma sepIn_empty (S : Finset (Clause α)) (D : ℕ) : SepIn S D ∅ := by
  intro C hC
  simp at hC

/-- **Greedy.** Inside any `X ⊆ S ⊆ F`, pick clauses outside `Bad` one at a time,
deleting the `2R`-ball (in `graphOf F`) of each pick. The picks are pairwise
`(2R+1)`-separated in `graphOf S`, and each pick deletes at most `B` clauses. -/
theorem greedy (F S Bad : Finset (Clause α)) (R B : ℕ) (hSF : S ⊆ F)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B) :
    ∀ X ⊆ S, ∃ Q ⊆ X, SepIn S (2 * R + 1) Q ∧ X.card ≤ Bad.card + B * Q.card := by
  classical
  intro X
  induction X using Finset.strongInduction with
  | H X ih =>
  intro hXS
  by_cases hXB : X ⊆ Bad
  · exact ⟨∅, empty_subset _, sepIn_empty _ _, by simpa using card_le_card hXB⟩
  obtain ⟨C, hCX, hCB⟩ := not_subset.mp hXB
  have hCF : C ∈ F := hSF (hXS hCX)
  have hCball : C ∈ ball F (2 * R) C :=
    mem_ball.mpr ⟨hCF, hCF, hCF, SimpleGraph.Walk.nil, by simp⟩
  set X' := X \ ball F (2 * R) C with hX'
  have hCX' : C ∉ X' := fun h => (mem_sdiff.mp h).2 hCball
  have hX'X : X' ⊂ X := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h => hCX' (h ▸ hCX)⟩
  obtain ⟨Q', hQ'X', hsep', hcard'⟩ := ih X' hX'X (sdiff_subset.trans hXS)
  have hfar : ∀ D ∈ Q', ¬ Near S (2 * R + 1) C D := by
    intro D hD hn
    have hDX' := hQ'X' hD
    have hDF : D ∈ F := hSF (hXS (mem_sdiff.mp hDX').1)
    exact (mem_sdiff.mp hDX').2 (mem_ball.mpr ⟨hDF, hn.mono hSF⟩)
  have hCQ' : C ∉ Q' := fun h => hCX' (hQ'X' h)
  refine ⟨insert C Q', insert_subset hCX (hQ'X'.trans sdiff_subset), ?_, ?_⟩
  · intro D hD D' hD' hne
    rcases mem_insert.mp hD with h1 | h1 <;> rcases mem_insert.mp hD' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1]; exact hfar D' h2
    · rw [h2]; exact fun hn => hfar D h1 hn.symm
    · exact hsep' D h1 D' h2 hne
  · have h1 := card_sdiff_add_card_inter X (ball F (2 * R) C)
    have h2 : (X ∩ ball F (2 * R) C).card ≤ B :=
      (card_le_card inter_subset_right).trans (hball C hCF hCB)
    rw [card_insert_of_notMem hCQ', mul_add, mul_one]
    rw [← hX'] at h1
    omega

/-! ### The measure `ν` -/

variable [Fintype α]

/-- One past the largest position: every cut at `k0 ≥ Kmax pos` contains all variables. -/
def Kmax (pos : α → ℕ) : ℕ := (univ.image pos).sup id + 1

/-- `Q` is admissible for `S` at the cut `{v | pos v < k0}`. -/
def Adm (S : Finset (Clause α)) (R : ℕ) (pos : α → ℕ) (k0 : ℕ) (Q : Finset (Clause α)) :
    Prop :=
  Q ⊆ S ∧ (∀ C ∈ Q, Crosses (fun v => pos v < k0) C) ∧ SepIn S (2 * R + 1) Q

/-- Largest admissible set at one cut. -/
noncomputable def nuAt (S : Finset (Clause α)) (R : ℕ) (pos : α → ℕ) (k0 : ℕ) : ℕ := by
  classical exact (S.powerset.filter (Adm S R pos k0)).sup card

/-- The measure `ν`: the maximum of `nuAt` over all threshold cuts. -/
noncomputable def nu (S : Finset (Clause α)) (R : ℕ) (pos : α → ℕ) : ℕ :=
  (range (Kmax pos)).sup (nuAt S R pos)

variable {S : Finset (Clause α)} {R : ℕ} {pos : α → ℕ}

omit [Fintype α] in
lemma card_le_nuAt {k0 : ℕ} {Q : Finset (Clause α)} (hQ : Adm S R pos k0 Q) :
    Q.card ≤ nuAt S R pos k0 := by
  classical
  unfold nuAt
  exact le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hQ.1, hQ⟩)

omit [Fintype α] in
lemma exists_nuAt (k0 : ℕ) : ∃ Q, Adm S R pos k0 Q ∧ Q.card = nuAt S R pos k0 := by
  classical
  unfold nuAt
  obtain ⟨Q, hQ, h⟩ := exists_mem_eq_sup (S.powerset.filter (Adm S R pos k0))
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, empty_subset _, by simp, sepIn_empty _ _⟩⟩ card
  exact ⟨Q, (mem_filter.mp hQ).2, h.symm⟩

lemma nuAt_le_nu (k0 : ℕ) : nuAt S R pos k0 ≤ nu S R pos := by
  by_cases hk : k0 < Kmax pos
  · exact le_sup (f := nuAt S R pos) (mem_range.mpr hk)
  · obtain ⟨Q, hQ, hc⟩ := exists_nuAt (S := S) (R := R) (pos := pos) k0
    have hQe : Q = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro C hC
      obtain ⟨v, -, hv⟩ := (hQ.2.1 C hC).2
      apply hv
      have : id (pos v) ≤ (univ.image pos).sup id := le_sup (mem_image_of_mem pos (mem_univ v))
      simp only [Kmax, id] at this hk
      omega
    rw [← hc, hQe, card_empty]
    exact Nat.zero_le _

lemma card_le_nu {k0 : ℕ} {Q : Finset (Clause α)} (hQ : Adm S R pos k0 Q) :
    Q.card ≤ nu S R pos :=
  (card_le_nuAt hQ).trans (nuAt_le_nu k0)

lemma exists_nu (S : Finset (Clause α)) (R : ℕ) (pos : α → ℕ) :
    ∃ k0 Q, Adm S R pos k0 Q ∧ Q.card = nu S R pos := by
  unfold nu
  obtain ⟨k0, -, h⟩ := exists_mem_eq_sup (range (Kmax pos))
    ⟨0, mem_range.mpr (Nat.succ_pos _)⟩ (nuAt S R pos)
  obtain ⟨Q, hQ, hc⟩ := exists_nuAt (S := S) (R := R) (pos := pos) k0
  exact ⟨k0, Q, hQ, hc.trans h.symm⟩

/-- **Subadditivity** of `ν` under union of labels. -/
theorem nu_union_le (S₁ S₂ : Finset (Clause α)) (R : ℕ) (pos : α → ℕ) :
    nu (S₁ ∪ S₂) R pos ≤ nu S₁ R pos + nu S₂ R pos := by
  classical
  obtain ⟨k0, Q, hQ, hc⟩ := exists_nu (S₁ ∪ S₂) R pos
  have hsplit := card_filter_add_card_filter_not (s := Q) (· ∈ S₁)
  have h1 : Adm S₁ R pos k0 (Q.filter (· ∈ S₁)) :=
    ⟨fun C hC => (mem_filter.mp hC).2,
      fun C hC => hQ.2.1 C (mem_filter.mp hC).1,
      (hQ.2.2.subset (filter_subset _ _)).mono subset_union_left⟩
  have h2 : Adm S₂ R pos k0 (Q.filter (· ∉ S₁)) := by
    refine ⟨fun C hC => ?_, fun C hC => hQ.2.1 C (mem_filter.mp hC).1,
      (hQ.2.2.subset (filter_subset _ _)).mono subset_union_right⟩
    obtain ⟨hCQ, hC1⟩ := mem_filter.mp hC
    rcases mem_union.mp (hQ.1 hCQ) with h | h
    · exact absurd h hC1
    · exact h
  have := card_le_nu h1
  have := card_le_nu h2
  omega

/-- `ν` of an axiom line is at most one. -/
theorem nu_singleton_le (C : Clause α) (R : ℕ) (pos : α → ℕ) : nu {C} R pos ≤ 1 := by
  obtain ⟨k0, Q, hQ, hc⟩ := exists_nu {C} R pos
  rw [← hc]
  simpa using card_le_card hQ.1

end ObddLB
