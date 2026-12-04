/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.LemmaA
import ObddLB.LemmaB
import ObddLB.Greedy
import Mathlib.Tactic.FieldSimp

/-!
# Theorem D: every OBDD(∧) refutation has a wide line

Deterministic main theorem (paper Theorem 5.1), formalized with local-sparsity block
size `b := t0`.

* `Refutation F`: a sequence of clause families (lines). Each line is an axiom `{C}`
  with `C ∈ F`, or the union of two earlier lines. The last line is unsatisfiable.
  OBDD(∧) proofs compute the conjunction of each line in some fixed order; the width
  of line `j` at a threshold cut is `cutWidth (fun z => CNFSat z (label j)) cut`.
* The measure `ν = nu · R pos` (in `Greedy.lean`) is subadditive and `≤ 1` on axioms.

Proof outline:
1. Expansion on subfamilies of size `≤ t0` gives local sparsity `LS(t0, 1/β)`.
2. Any dense `T` inside a line `S` (`ρ|vars T| < |T|`) gives `B·ν(S) ≥ (ρ−1/β)t0 − |Bad|`,
   via Lemma B and the greedy bound.
3. The last line is UNSAT, so by `hall_sat` it contains a Hall violator, which is dense.
   So `ν(last) ≥ 3θ`.
4. The first line with `ν > θ` has `ν ≤ 2θ`. It is therefore sub-critical, by step 2.
5. Lemma A on that line, with the maximizing separated crossing set, gives width `2^r`
   for some `r > θ`.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- An OBDD(∧) refutation of `F`, recorded by the clause families its lines compute. -/
structure Refutation (F : Finset (Clause α)) where
  len : ℕ
  label : Fin (len + 1) → Finset (Clause α)
  step : ∀ j, (∃ C ∈ F, label j = {C}) ∨
    (∃ i₁ i₂, i₁ < j ∧ i₂ < j ∧ label j = label i₁ ∪ label i₂)
  unsat : ∀ σ, ¬ CNFSat σ (label (Fin.last len))

/-- Every line consists of axioms. -/
theorem Refutation.label_subset {F : Finset (Clause α)} (P : Refutation F)
    (j : Fin (P.len + 1)) : P.label j ⊆ F := by
  refine WellFoundedLT.induction (motive := fun j => P.label j ⊆ F) j ?_
  intro j ih
  rcases P.step j with ⟨C, hC, h⟩ | ⟨i₁, i₂, h₁, h₂, h⟩
  · rw [h]; exact singleton_subset_iff.mpr hC
  · rw [h]; exact union_subset (ih i₁ h₁) (ih i₂ h₂)

/-- **Stopping.** For a measure that is subadditive and `≤ 1` on axioms, if the last
line has measure `> θ ≥ 1`, then some line has measure in `(θ, 2θ]`. -/
theorem Refutation.stopping {F : Finset (Clause α)} (P : Refutation F)
    (μ : Finset (Clause α) → ℕ) (hsub : ∀ S₁ S₂, μ (S₁ ∪ S₂) ≤ μ S₁ + μ S₂)
    (hax : ∀ C, μ {C} ≤ 1) (θ : ℝ) (hθ : 1 ≤ θ)
    (hfin : θ < μ (P.label (Fin.last P.len))) :
    ∃ j, θ < μ (P.label j) ∧ (μ (P.label j) : ℝ) ≤ 2 * θ := by
  classical
  obtain ⟨j, hj, hmin⟩ := (univ.filter fun j => θ < μ (P.label j)).exists_min_image id
    ⟨Fin.last P.len, mem_filter.mpr ⟨mem_univ _, hfin⟩⟩
  refine ⟨j, (mem_filter.mp hj).2, ?_⟩
  have below : ∀ i < j, (μ (P.label i) : ℝ) ≤ θ := by
    intro i hi
    by_contra h
    exact absurd (hmin i (mem_filter.mpr ⟨mem_univ _, not_le.mp h⟩)) (not_le.mpr hi)
  rcases P.step j with ⟨C, -, hC⟩ | ⟨i₁, i₂, h₁, h₂, h⟩
  · rw [hC]
    have : (μ {C} : ℝ) ≤ 1 := by exact_mod_cast hax C
    linarith
  · rw [h]
    have : (μ (P.label i₁ ∪ P.label i₂) : ℝ) ≤ μ (P.label i₁) + μ (P.label i₂) := by
      exact_mod_cast hsub _ _
    linarith [below i₁ h₁, below i₂ h₂]

/-- **Local sparsity from expansion** (`b = t0`): a variable set of size `≤ t0` contains
at most `|V|/β` clauses of `T ⊆ F`. -/
theorem localSparse (F T : Finset (Clause α)) (hTF : T ⊆ F) (β : ℝ) (t0 : ℕ)
    (hβ1 : 1 < β) (ht0 : 1 ≤ t0)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (V : Finset α) (hV : V.card ≤ t0) :
    ((T.filter fun C => C.vars ⊆ V).card : ℝ) ≤ 1 / β * V.card := by
  set X := T.filter fun C => C.vars ⊆ V
  have hXF : X ⊆ F := (filter_subset _ _).trans hTF
  have hvars : ∀ Y ⊆ X, (varsOf Y).card ≤ V.card := by
    intro Y hY
    apply card_le_card
    exact biUnion_subset.mpr fun C hC => (mem_filter.mp (hY hC)).2
  have hβ0 : 0 < β := by linarith
  by_cases hX : X.card ≤ t0
  · have h1 := hexp X hXF hX
    have h2 : ((varsOf X).card : ℝ) ≤ V.card := by exact_mod_cast hvars X subset_rfl
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hβ0]
    linarith
  · exfalso
    obtain ⟨Y, hYX, hYc⟩ := exists_subset_card_eq (s := X) (n := t0) (by omega)
    have h1 := hexp Y (hYX.trans hXF) (by omega)
    have h2 : ((varsOf Y).card : ℝ) ≤ t0 := by exact_mod_cast (hvars Y hYX).trans hV
    rw [hYc] at h1
    have : (1 : ℝ) ≤ t0 := by exact_mod_cast ht0
    nlinarith

variable [Fintype α]

/-- **Dense ⇒ large ν.** If a line `S ⊆ F` contains `T` with `ρ|vars T| < |T|`, then
`(ρ − 1/β)·t0 − |Bad| ≤ B·ν(S)`. -/
theorem dense_nu (F S T Bad : Finset (Clause α)) (hSF : S ⊆ F) (hTS : T ⊆ S)
    (β ρ : ℝ) (t0 R B : ℕ) (hβ1 : 1 < β) (ht0 : 1 ≤ t0) (hρβ : 1 / β < ρ)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (pos : α → ℕ) (hpos : Function.Injective pos)
    (hT : ρ * ((varsOf T).card : ℝ) < T.card) :
    (ρ - 1 / β) * t0 - Bad.card ≤ (B : ℝ) * nu S R pos := by
  classical
  have hβ0 : 0 < β := by linarith
  have hρ0 : 0 ≤ ρ := le_of_lt (lt_of_le_of_lt (by positivity) hρβ)
  have hTne : T.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    have : (0 : ℝ) ≤ ρ * ((varsOf (∅ : Finset (Clause α))).card : ℝ) := by positivity
    simp at hT
    linarith
  obtain ⟨k0, hk0⟩ := lemmaB T pos hpos.injOn t0 ht0 (1 / β) ρ hρβ
    (fun V hV => localSparse F T (hTS.trans hSF) β t0 hβ1 ht0 hexp V hV) hT.le hTne
  set X := T.filter fun C => Crosses (fun v => pos v < k0) C with hXdef
  obtain ⟨Q, hQX, hQsep, hQc⟩ := greedy F S Bad R B hSF hball X ((filter_subset _ _).trans hTS)
  have hadm : Adm S R pos k0 Q :=
    ⟨hQX.trans ((filter_subset _ _).trans hTS),
      fun C hC => (mem_filter.mp (hQX hC)).2, hQsep⟩
  have hQnu : (Q.card : ℝ) ≤ nu S R pos := by exact_mod_cast card_le_nu hadm
  have hQc' : (X.card : ℝ) ≤ Bad.card + B * Q.card := by exact_mod_cast hQc
  have hB0 : (0 : ℝ) ≤ B := by positivity
  have := mul_le_mul_of_nonneg_left hQnu hB0
  have hk0' : (ρ - 1 / β) * t0 ≤ (X.card : ℝ) := by
    convert hk0 using 3
  linarith

/-- **Theorem D (deterministic main theorem).** Let `F` be a family of proper
`k`-clauses with expansion `E(t0)`, and let all clauses outside `Bad` have `2R`-balls of
size `≤ B` in `graphOf F`. Put `θ = ((ρ − 1/β)·t0 − |Bad|)/(3B)`, with the
parameters of Lemma A and `1/β < ρ`. If `θ ≥ 1`, then every OBDD(∧) refutation of `F`,
in the order given by any injective `pos`, has a line `j` and a threshold cut `k0`
where the line's width is at least `2^r` with `r > θ`. -/
theorem theoremD (F : Finset (Clause α)) (k : ℕ)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hρβ : 1 / β < ρ)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (Bad : Finset (Clause α)) (B : ℕ) (hB : 1 ≤ B)
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (pos : α → ℕ) (hpos : Function.Injective pos)
    (hθ : 1 ≤ ((ρ - 1 / β) * t0 - Bad.card) / (3 * B))
    (P : Refutation F) :
    ∃ (j : Fin (P.len + 1)) (k0 r : ℕ), ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) < (r : ℝ) ∧
      2 ^ r ≤ cutWidth (fun z => CNFSat z (P.label j)) (fun v => pos v < k0) := by
  classical
  set θ : ℝ := ((ρ - 1 / β) * t0 - Bad.card) / (3 * B) with hθdef
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hβ0 : 0 < β := by linarith
  have hnum : (ρ - 1 / β) * t0 - Bad.card = 3 * B * θ := by
    rw [hθdef]; field_simp
  -- t0 ≥ 1
  have ht01 : 1 ≤ t0 := by
    by_contra h
    have h0 : t0 = 0 := by omega
    rw [h0, Nat.cast_zero, mul_zero] at hnum
    have : (0 : ℝ) ≤ Bad.card := Nat.cast_nonneg _
    have : 0 < 3 * (B : ℝ) * θ := mul_pos (mul_pos (by norm_num) hB0) (by linarith)
    linarith
  -- dense ⇒ ν ≥ 3θ
  have hdense : ∀ j T, T ⊆ P.label j → ρ * ((varsOf T).card : ℝ) < T.card →
      3 * θ ≤ nu (P.label j) R pos := by
    intro j T hT hd
    have h := dense_nu F (P.label j) T Bad (P.label_subset j) hT β ρ t0 R B hβ1 ht01 hρβ
      hexp hball pos hpos hd
    rw [hnum] at h
    have : 3 * θ * B ≤ (nu (P.label j) R pos : ℝ) * B := by linarith
    exact le_of_mul_le_mul_right this hB0
  -- the last line contains a Hall violator
  have hfin : θ < nu (P.label (Fin.last P.len)) R pos := by
    have hviol : ∃ W ⊆ P.label (Fin.last P.len), (varsOf W).card < W.card := by
      by_contra hno
      push Not at hno
      obtain ⟨σ, hσ⟩ := hall_sat (P.label (Fin.last P.len)) id fun W hW => hno W hW
      exact P.unsat σ hσ
    obtain ⟨W, hW, hWc⟩ := hviol
    have hWc' : ((varsOf W).card : ℝ) < W.card := by exact_mod_cast hWc
    have : ρ * ((varsOf W).card : ℝ) ≤ (varsOf W).card := by
      have : (0 : ℝ) ≤ (varsOf W).card := Nat.cast_nonneg _
      nlinarith
    have := hdense _ W hW (by linarith)
    linarith
  -- the stopping line
  obtain ⟨j, hj1, hj2⟩ := P.stopping (fun S => nu S R pos) (fun S₁ S₂ => nu_union_le S₁ S₂ R pos)
    (fun C => nu_singleton_le C R pos) θ hθ hfin
  -- it is sub-critical
  have hsub : ∀ T ⊆ P.label j, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ) := by
    intro T hT
    by_contra h
    have := hdense j T hT (not_le.mp h)
    linarith
  -- pricing by Lemma A
  obtain ⟨k0, Q, hQ, hQc⟩ := exists_nu (P.label j) R pos
  have hSF := P.label_subset j
  let e := Q.equivFin.symm
  let gad : Fin Q.card → Clause α := fun i => (e i).1
  have hgadQ : ∀ i, gad i ∈ Q := fun i => (e i).2
  have hgadS : ∀ i, gad i ∈ P.label j := fun i => hQ.1 (hgadQ i)
  have hcross : ∀ i, Crosses (fun v => pos v < k0) (gad i) := fun i => hQ.2.1 _ (hgadQ i)
  choose a ha haL using fun i => (hcross i).1
  choose b hb hbL using fun i => (hcross i).2
  have hsep : ∀ i i', i ≠ i' → ∀ p : (graphOf (P.label j)).Walk ⟨gad i, hgadS i⟩
      ⟨gad i', hgadS i'⟩, 2 * R + 1 ≤ p.length := by
    intro i i' hii p
    have hne : gad i ≠ gad i' := fun h => hii (e.injective (Subtype.ext h))
    by_contra hp
    exact hQ.2.2 _ (hgadQ i) _ (hgadQ i') hne ⟨hgadS i, hgadS i', p, not_le.mp hp⟩
  have hw := lemmaA (P.label j) k (fun C hC => hproper C (hSF hC)) (fun C hC => hk C (hSF hC))
    β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 (fun T hT => hexp T (hT.trans hSF)) hsub
    (fun v => pos v < k0) gad hgadS a b ha hb haL hbL hsep
  refine ⟨j, k0, Q.card, ?_, hw⟩
  rw [hQc]
  exact hj1

end ObddLB
