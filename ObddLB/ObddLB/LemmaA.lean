/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Width
import ObddLB.HallSat
import ObddLB.HallR

/-!
# Lemma A: sub-critical lines are priced by separated crossings

`S` is a family of proper `k`-clauses with:
- expansion on small subfamilies: `|T| ≤ t0 → β|T| ≤ |vars T|`;
- hereditary density `≤ ρ < 1`.

Let `gad i` (`i < r`) be clauses of `S` crossing the cut `L`, with `a i ∈ L` and
`b i ∉ L`, pairwise at walk-distance `≥ 2R+1` in the clause graph of `S`. Then `∧S` has at
least `2^r` distinct subfunctions at the cut.

No "no two shared variables" hypothesis is needed. Degenerate shortenings
produce tiny Hall violators, which expansion excludes.

Proof (paper Lemma 3.2):
1. Build the residual family `R(S)`: units falsify the gadgets' other literals,
   and the `a`/`b` literals are deleted from the other clauses.
2. Prove Hall's condition for `R(S)`: a minimal violator is connected, and
   counting (expansion or density) against the Steiner bound rules it out.
3. Hall's theorem gives a satisfying assignment, which yields a NAND
   certificate (`nand_width`).
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- **Lemma A, restriction form.** Under the hypotheses of Lemma A (no cut needed), some
assignment `σ` to the variables other than the `a i`, `b i` restricts `∧S` to the
conjunction of the independent 2-clauses `(a i = sa i) ∨ (b i = sb i)`. This is the form
used for structured (vtree) lines, where it is priced by a 1-fooling set. -/
theorem lemmaA_restrict (S : Finset (Clause α)) (k : ℕ)
    (hproper : ∀ C ∈ S, C.Proper) (hk : ∀ C ∈ S, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hexp : ∀ T ⊆ S, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hdens : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    {r : ℕ}
    (gad : Fin r → Clause α) (hgadS : ∀ i, gad i ∈ S)
    (a b : Fin r → α) (ha : ∀ i, a i ∈ (gad i).vars) (hb : ∀ i, b i ∈ (gad i).vars)
    (hsep : ∀ i j, i ≠ j → ∀ p : (graphOf S).Walk ⟨gad i, hgadS i⟩ ⟨gad j, hgadS j⟩,
      2 * R + 1 ≤ p.length) :
    ∃ (σ : α → Bool) (sa sb : Fin r → Bool), Function.Injective a ∧ Function.Injective b ∧
      ∀ z : α → Bool, (∀ v, (∀ i, v ≠ a i ∧ v ≠ b i) → z v = σ v) →
        (CNFSat z S ↔ ∀ i, z (a i) = sa i ∨ z (b i) = sb i) := by
  classical
  have hsep' : Separated S R gad hgadS := hsep
  obtain ⟨σ0, hσ0⟩ := hall_sat (RU gad a b S) (rcl a b)
    (rHall (hgadS := hgadS) k hproper hk β ρ t0 hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0 hexp hdens
      ha hb hsep')
  choose la hla hla1 using fun i => mem_vars.mp (ha i)
  choose lb hlb hlb1 using fun i => mem_vars.mp (hb i)
  -- variables of distinct gadgets differ
  have hdis : ∀ {i j : Fin r} {v : α}, v ∈ (gad i).vars → v ∈ (gad j).vars → i = j := by
    intro i j v hvi hvj
    by_contra hij
    exact hsep'.vars_disjoint hR1 hij hvi hvj
  have hainj : Function.Injective a := fun i j h => hdis (ha i) (by rw [h]; exact ha j)
  have hbinj : Function.Injective b := fun i j h => hdis (hb i) (by rw [h]; exact hb j)
  refine ⟨σ0, fun i => (la i).2, fun i => (lb i).2, hainj, hbinj, ?_⟩
  intro z hz
  constructor
  · intro hS i
    obtain ⟨l, hl, hzl⟩ := hS (gad i) (hgadS i)
    by_cases hlA : l.1 = a i
    · left
      have : l = la i := hproper _ (hgadS i) l hl (la i) (hla i) (by rw [hlA, hla1 i])
      rw [← hlA, hzl, this]
    by_cases hlB : l.1 = b i
    · right
      have : l = lb i := hproper _ (hgadS i) l hl (lb i) (hlb i) (by rw [hlB, hlb1 i])
      rw [← hlB, hzl, this]
    exfalso
    have hx : (Sum.inr (i, l) : RIdx α r) ∈ RU gad a b S := mem_RU_inr.mpr ⟨hl, hlA, hlB⟩
    obtain ⟨m, hm, hσm⟩ := hσ0 _ hx
    simp only [rcl, mem_singleton] at hm
    subst hm
    have hlv : l.1 ∈ (gad i).vars := mem_vars.mpr ⟨l, hl, rfl⟩
    have hzσ : z l.1 = σ0 l.1 := hz l.1 (fun j => by
      by_cases hji : j = i
      · subst hji; exact ⟨hlA, hlB⟩
      · refine ⟨fun h => hji (hdis (by rw [← h]; exact hlv) (ha j)).symm, ?_⟩
        exact fun h => hji (hdis (by rw [← h]; exact hlv) (hb j)).symm)
    simp only at hσm
    rw [hzσ, hσm] at hzl
    cases h : l.2 <;> simp [h] at hzl
  · intro hab C hC
    by_cases hCg : C ∈ univ.image gad
    · obtain ⟨i, _, rfl⟩ := mem_image.mp hCg
      rcases hab i with h | h
      · exact ⟨la i, hla i, by rw [hla1 i]; exact h⟩
      · exact ⟨lb i, hlb i, by rw [hlb1 i]; exact h⟩
    · have hx : (Sum.inl C : RIdx α r) ∈ RU gad a b S := mem_RU_inl.mpr ⟨hC, hCg⟩
      obtain ⟨l, hl, hσl⟩ := hσ0 _ hx
      simp only [rcl, mem_filter] at hl
      refine ⟨l, hl.1, ?_⟩
      have hnab : ∀ j, l.1 ≠ a j ∧ l.1 ≠ b j := by
        intro j
        constructor
        · intro h; apply hl.2; simp [abSet, h]
        · intro h; apply hl.2; simp [abSet, h]
      rw [hz l.1 hnab]
      exact hσl

/-- **Lemma A.** A sub-critical line with `r` pairwise separated clauses crossing the cut `L`
has at least `2^r` distinct subfunctions at `L`. -/
theorem lemmaA (S : Finset (Clause α)) (k : ℕ)
    (hproper : ∀ C ∈ S, C.Proper) (hk : ∀ C ∈ S, C.vars.card = k)
    (β ρ : ℝ) (t0 R : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hexp : ∀ T ⊆ S, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hdens : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    (L : α → Prop) [DecidablePred L] {r : ℕ}
    (gad : Fin r → Clause α) (hgadS : ∀ i, gad i ∈ S)
    (a b : Fin r → α) (ha : ∀ i, a i ∈ (gad i).vars) (hb : ∀ i, b i ∈ (gad i).vars)
    (haL : ∀ i, L (a i)) (hbL : ∀ i, ¬ L (b i))
    (hsep : ∀ i j, i ≠ j → ∀ p : (graphOf S).Walk ⟨gad i, hgadS i⟩ ⟨gad j, hgadS j⟩,
      2 * R + 1 ≤ p.length) :
    2 ^ r ≤ cutWidth (fun z => CNFSat z S) L := by
  obtain ⟨σ, sa, sb, hainj, hbinj, hf⟩ := lemmaA_restrict S k hproper hk β ρ t0 R hβ1 hβk
    hρ0 hρ1 hR1 hRβ hRρ ht0 hexp hdens gad hgadS a b ha hb hsep
  exact nand_width (fun z => CNFSat z S) L a b haL hbL hainj hbinj sa sb σ hf

end ObddLB
