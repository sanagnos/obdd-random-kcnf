/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.TheoremD
import ObddLB.HallSat

/-!
# The final representation: Proposition `prop:final` (i), deterministic part

* `NandCert f L V r`: a NAND certificate of rank `r` for `f` at the cut `L`, with the
  `a`/`b` variables in `V` (paper Lemma `lem:nand`, Remark `rem:restrict`). It prices both
  the cut width (`NandCert.width`) and every rectangle cover over `(L, ¬L)`
  (`NandCert.rect`).
* `propFinal_cert`: **Proposition final (i), generic form.** A family `S ⊆ F` with
  expansion (on `F`), the ball bound (on `F`, with a `Bad` set), hereditary density
  `≤ ρ < 1`, and a subfamily `W` of density `> d > 1/β` has, in every injective order, a
  cut carrying a NAND certificate for `∧S` of rank `q` with
  `(d − 1/β) t0 − |Bad| ≤ B q`. Nothing ties `S` to a random model; `F = S` is allowed.
* `propFinal_sat`: such an `S` is satisfiable (Hall).
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-! ### NAND certificates -/

/-- A NAND certificate of rank `r` for `f` at the cut `L`, with `a`/`b` variables in `V`. -/
def NandCert (f : (α → Bool) → Prop) (L : α → Prop) (V : Finset α) (r : ℕ) : Prop :=
  ∃ (a b : Fin r → α) (σ : α → Bool) (sa sb : Fin r → Bool),
    (∀ i, L (a i)) ∧ (∀ i, ¬ L (b i)) ∧ (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
    Function.Injective a ∧ Function.Injective b ∧
    ∀ z : α → Bool, (∀ v, (∀ i, v ≠ a i ∧ v ≠ b i) → z v = σ v) →
      (f z ↔ ∀ i, z (a i) = sa i ∨ z (b i) = sb i)

theorem NandCert.width [Fintype α] {f : (α → Bool) → Prop} {L : α → Prop} [DecidablePred L]
    {V : Finset α} {r : ℕ} (h : NandCert f L V r) : 2 ^ r ≤ cutWidth f L := by
  obtain ⟨a, b, σ, sa, sb, ha, hb, -, -, hai, hbi, hf⟩ := h
  exact nand_width f L a b ha hb hai hbi sa sb σ hf

theorem NandCert.rect [Fintype α] {f : (α → Bool) → Prop} {L : α → Prop} [DecidablePred L]
    {V : Finset α} {r : ℕ} (h : NandCert f L V r)
    {ι : Type*} (s : Finset ι) (P Q : ι → (α → Bool) → Prop)
    (hcover : ∀ x y, f (merge L x y) ↔ ∃ j ∈ s, P j x ∧ Q j y) : 2 ^ r ≤ s.card := by
  obtain ⟨a, b, σ, sa, sb, ha, hb, -, -, hai, hbi, hf⟩ := h
  exact nand_rect_cover f L a b ha hb hai hbi sa sb σ hf s P Q hcover

/-! ### Proposition final (i), generic -/

section PropFinal

variable [Fintype α]

/-- **Proposition final (i), generic certificate form.** -/
theorem propFinal_cert (F S W Bad : Finset (Clause α)) (hSF : S ⊆ F) (hWS : W ⊆ S) (k : ℕ)
    (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β ρ d : ℝ) (t0 R B : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0) (ht01 : 1 ≤ t0) (hdβ : 1 / β < d)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hball : ∀ C ∈ F, C ∉ Bad → (ball F (2 * R) C).card ≤ B)
    (hsub : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    (hW : d * ((varsOf W).card : ℝ) < W.card)
    (pos : α → ℕ) (hpos : Function.Injective pos) :
    ∃ k0 q : ℕ, (d - 1 / β) * t0 - Bad.card ≤ (B : ℝ) * q ∧
      NandCert (fun z => CNFSat z S) (fun v => pos v < k0) (varsOf S) q := by
  classical
  have hnu := dense_nu F S W Bad hSF hWS β d t0 R B hβ1 ht01 hdβ hexp hball pos hpos hW
  obtain ⟨k0, Q, hQ, hQc⟩ := exists_nu S R pos
  refine ⟨k0, Q.card, by rw [hQc]; exact hnu, ?_⟩
  let e := Q.equivFin.symm
  let gad : Fin Q.card → Clause α := fun i => (e i).1
  have hgadQ : ∀ i, gad i ∈ Q := fun i => (e i).2
  have hgadS : ∀ i, gad i ∈ S := fun i => hQ.1 (hgadQ i)
  have hcross : ∀ i, Crosses (fun v => pos v < k0) (gad i) := fun i => hQ.2.1 _ (hgadQ i)
  choose a ha haL using fun i => (hcross i).1
  choose b hb hbL using fun i => (hcross i).2
  have hsep : ∀ i i', i ≠ i' → ∀ p : (graphOf S).Walk ⟨gad i, hgadS i⟩
      ⟨gad i', hgadS i'⟩, 2 * R + 1 ≤ p.length := by
    intro i i' hii p
    have hne : gad i ≠ gad i' := fun h => hii (e.injective (Subtype.ext h))
    by_contra hp
    exact hQ.2.2 _ (hgadQ i) _ (hgadQ i') hne ⟨hgadS i, hgadS i', p, not_le.mp hp⟩
  obtain ⟨σ, sa, sb, hai, hbi, hf⟩ := lemmaA_restrict S k (fun C hC => hproper C (hSF hC))
    (fun C hC => hk C (hSF hC)) β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ ht0
    (fun T hT => hexp T (hT.trans hSF)) hsub gad hgadS a b ha hb hsep
  have hvS : ∀ i, ∀ v ∈ (gad i).vars, v ∈ varsOf S := fun i v hv =>
    mem_biUnion.mpr ⟨gad i, hgadS i, hv⟩
  exact ⟨a, b, σ, sa, sb, haL, hbL, fun i => hvS i _ (ha i), fun i => hvS i _ (hb i),
    hai, hbi, hf⟩

end PropFinal

/-- A family of hereditary density `≤ ρ < 1` is satisfiable (Hall). -/
theorem propFinal_sat (S : Finset (Clause α)) (ρ : ℝ) (hρ1 : ρ < 1)
    (hsub : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ)) :
    ∃ z : α → Bool, CNFSat z S := by
  classical
  obtain ⟨σ, hσ⟩ := hall_sat S id (fun W hW => by
    have h1 := hsub W hW
    have h2 : (0 : ℝ) ≤ (varsOf W).card := Nat.cast_nonneg _
    have h3 : ρ * ((varsOf W).card : ℝ) ≤ (varsOf W).card := by
      by_cases h : ρ ≤ 0
      · nlinarith
      · nlinarith
    have : (W.card : ℝ) ≤ (varsOf W).card := h1.trans h3
    exact_mod_cast this)
  exact ⟨σ, fun C hC => hσ C hC⟩

end ObddLB
