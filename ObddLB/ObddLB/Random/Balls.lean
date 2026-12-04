/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Greedy

/-!
# Few clauses with large balls: the deterministic part

Fix a clause family `F`, a degree bound `deg` (any function with
`#{C ∈ F : v ∈ vars C} ≤ deg v`), and a threshold `d0`. A variable is *heavy* if
`deg v > d0`; a clause is heavy if it has a heavy variable.

* `Bad F deg d0 R`: the clauses `C ∈ F` whose `2R`-ball contains a heavy clause.
* `ball_card_le_of_not_bad`: off `Bad`, the `2R`-ball has at most
  `Bnd k d0 R = (2R+1)(k d0)^{2R}` clauses.
* `bad_card_le`: `|Bad| ≤ Bnd k d0 R · Σ_{v heavy} deg v`.

Both come from one fact (`lowWithin_of_walk`): along a walk whose vertices other than the
last are not heavy, every step goes through a shared variable of degree `≤ d0`, so the
start is in the `j`-th "low layer" of the end (`LowChain`), and layers have at most
`(k d0)^j` clauses.
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

section Low

variable (F : Finset (Clause α)) (deg : α → ℕ) (d0 : ℕ)

/-- A clause with a variable of degree `> d0`. -/
def Heavy (C : Clause α) : Prop := ∃ v ∈ C.vars, d0 < deg v

/-- Two clauses sharing a variable of degree `≤ d0`. -/
def LowAdj (C D : Clause α) : Prop := ∃ v ∈ C.vars, v ∈ D.vars ∧ deg v ≤ d0

/-- `LowChain j C D`: a chain of `j` low adjacencies from `C` to `D` through clauses of `F`. -/
def LowChain : ℕ → Clause α → Clause α → Prop
  | 0, C, D => C = D
  | j + 1, C, D => ∃ E ∈ F, LowAdj deg d0 C E ∧ LowChain j E D

variable {F deg d0}

lemma LowAdj.symm {C D : Clause α} (h : LowAdj deg d0 C D) : LowAdj deg d0 D C := by
  obtain ⟨v, hC, hD, hv⟩ := h
  exact ⟨v, hD, hC, hv⟩

lemma LowChain.snoc : ∀ {j : ℕ} {C D E : Clause α}, LowChain F deg d0 j C D →
    LowAdj deg d0 D E → E ∈ F → LowChain F deg d0 (j + 1) C E
  | 0, C, D, E, h, hDE, hE => by
    simp only [LowChain] at h ⊢
    subst h
    exact ⟨E, hE, hDE, rfl⟩
  | j + 1, C, D, E, h, hDE, hE => by
    obtain ⟨G, hG, hCG, hGD⟩ := h
    exact ⟨G, hG, hCG, LowChain.snoc hGD hDE hE⟩

lemma LowChain.symm : ∀ {j : ℕ} {C D : Clause α}, C ∈ F → LowChain F deg d0 j C D →
    LowChain F deg d0 j D C
  | 0, C, D, _, h => by
    simp only [LowChain] at h ⊢
    exact h.symm
  | j + 1, C, D, hC, h => by
    obtain ⟨E, hE, hCE, hED⟩ := h
    exact LowChain.snoc (LowChain.symm hE hED) hCE.symm hC

open Classical in
/-- The low layers have at most `(k d0)^j` clauses. -/
lemma card_lowChain_le (k : ℕ) (hdeg : ∀ v, (F.filter fun C => v ∈ C.vars).card ≤ deg v)
    (hk : ∀ C ∈ F, C.vars.card ≤ k) :
    ∀ (j : ℕ) (C : Clause α), C.vars.card ≤ k →
      (F.filter (LowChain F deg d0 j C)).card ≤ (k * d0) ^ j := by
  intro j
  induction j with
  | zero =>
    intro C _
    rw [pow_zero]
    apply card_le_one.mpr
    intro a ha b hb
    have ha' : C = a := (mem_filter.mp ha).2
    have hb' : C = b := (mem_filter.mp hb).2
    exact ha'.symm.trans hb'
  | succ j ih =>
    intro C hC
    set N := F.filter (LowAdj deg d0 C)
    have hsub : F.filter (LowChain F deg d0 (j + 1) C) ⊆
        N.biUnion (fun E => F.filter (LowChain F deg d0 j E)) := by
      intro D hD
      obtain ⟨hDF, E, hE, hCE, hED⟩ := mem_filter.mp hD
      exact mem_biUnion.mpr ⟨E, mem_filter.mpr ⟨hE, hCE⟩, mem_filter.mpr ⟨hDF, hED⟩⟩
    have hN : N.card ≤ k * d0 := by
      have h1 : N ⊆ (C.vars.filter fun v => deg v ≤ d0).biUnion
          (fun v => F.filter fun D => v ∈ D.vars) := by
        intro D hD
        obtain ⟨hDF, v, hvC, hvD, hv⟩ := mem_filter.mp hD
        exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hvC, hv⟩, mem_filter.mpr ⟨hDF, hvD⟩⟩
      calc N.card ≤ ∑ v ∈ C.vars.filter (fun v => deg v ≤ d0),
              (F.filter fun D => v ∈ D.vars).card :=
            (card_le_card h1).trans card_biUnion_le
        _ ≤ ∑ _v ∈ C.vars.filter (fun v => deg v ≤ d0), d0 :=
            sum_le_sum fun v hv => (hdeg v).trans (mem_filter.mp hv).2
        _ ≤ C.vars.card * d0 := by
            rw [sum_const, smul_eq_mul]
            exact Nat.mul_le_mul_right _ (card_filter_le _ _)
        _ ≤ k * d0 := Nat.mul_le_mul_right _ hC
    calc (F.filter (LowChain F deg d0 (j + 1) C)).card
        ≤ ∑ E ∈ N, (F.filter (LowChain F deg d0 j E)).card :=
          (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _E ∈ N, (k * d0) ^ j :=
          sum_le_sum fun E hE => ih E (hk E (mem_filter.mp hE).1)
      _ = N.card * (k * d0) ^ j := by rw [sum_const, smul_eq_mul]
      _ ≤ (k * d0) * (k * d0) ^ j := Nat.mul_le_mul_right _ hN
      _ = (k * d0) ^ (j + 1) := (pow_succ' _ _).symm

/-- Along a walk whose heavy vertices are all equal to its endpoint, the start is in a
low layer of index `≤` the length. -/
lemma lowWithin_of_walk {u w : (F : Set (Clause α))} (p : (graphOf F).Walk u w)
    (hp : ∀ x ∈ p.support, Heavy deg d0 x.1 → x = w) :
    ∃ i ≤ p.length, LowChain F deg d0 i u.1 w.1 := by
  induction p with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | @cons a b c h q ih =>
    obtain ⟨i, hi, hch⟩ := ih (fun x hx => hp x (by simp [hx]))
    by_cases ha : Heavy deg d0 a.1
    · have := hp a (by simp) ha
      subst this
      exact ⟨0, Nat.zero_le _, rfl⟩
    · refine ⟨i + 1, by simp; omega, b.1, b.2, ?_, hch⟩
      obtain ⟨-, v, hv⟩ := h
      rw [mem_inter] at hv
      refine ⟨v, hv.1, hv.2, ?_⟩
      by_contra hlt
      exact ha ⟨v, hv.1, not_le.mp hlt⟩

end Low

instance (deg : α → ℕ) (d0 : ℕ) (C : Clause α) : Decidable (Heavy deg d0 C) := by
  unfold Heavy; infer_instance

/-- The clauses of `F` whose `2R`-ball contains a heavy clause. -/
noncomputable def Bad (F : Finset (Clause α)) (deg : α → ℕ) (d0 R : ℕ) : Finset (Clause α) :=
  F.filter fun C : Clause α => ((ball F (2 * R) C).filter (Heavy deg d0)).Nonempty

lemma mem_Bad {F : Finset (Clause α)} {deg : α → ℕ} {d0 R : ℕ} {C : Clause α} :
    C ∈ Bad F deg d0 R ↔ C ∈ F ∧ ∃ D ∈ ball F (2 * R) C, Heavy deg d0 D := by
  unfold Bad
  rw [mem_filter, filter_nonempty_iff]

/-- The ball-size bound `(2R+1)(k d0)^{2R}`. -/
def Bnd (k d0 R : ℕ) : ℕ := (2 * R + 1) * (k * d0) ^ (2 * R)

lemma sum_pow_le_Bnd (k d0 R : ℕ) (h : 1 ≤ k * d0) :
    ∑ i ∈ range (2 * R + 1), (k * d0) ^ i ≤ Bnd k d0 R := by
  unfold Bnd
  calc ∑ i ∈ range (2 * R + 1), (k * d0) ^ i ≤ ∑ _i ∈ range (2 * R + 1), (k * d0) ^ (2 * R) :=
        sum_le_sum fun i hi => Nat.pow_le_pow_right h (by simp at hi; omega)
    _ = _ := by simp

variable (F : Finset (Clause α)) (deg : α → ℕ) (d0 k R : ℕ)
  (hdeg : ∀ v, (F.filter fun C => v ∈ C.vars).card ≤ deg v)
  (hk : ∀ C ∈ F, C.vars.card ≤ k) (hkd : 1 ≤ k * d0)
include hdeg hk hkd

open Classical in
/-- Off `Bad`, balls are small. -/
theorem ball_card_le_of_not_bad (C : Clause α) (hC : C ∈ F) (hCB : C ∉ Bad F deg d0 R) :
    (ball F (2 * R) C).card ≤ Bnd k d0 R := by
  have hnh : ∀ D ∈ ball F (2 * R) C, ¬ Heavy deg d0 D := by
    intro D hD hh
    exact hCB (mem_Bad.mpr ⟨hC, D, hD, hh⟩)
  have hsub : ball F (2 * R) C ⊆ (range (2 * R + 1)).biUnion
      (fun i => F.filter (LowChain F deg d0 i C)) := by
    intro D hD
    obtain ⟨hDF, hC', hD', p, hp⟩ := mem_ball.mp hD
    have hall : ∀ x ∈ p.support, Heavy deg d0 x.1 → x = ⟨D, hD'⟩ := by
      intro x hx hh
      exfalso
      apply hnh x.1 _ hh
      refine mem_ball.mpr ⟨x.2, hC', x.2, p.takeUntil x hx, ?_⟩
      exact lt_of_le_of_lt (p.length_takeUntil_le_length hx) hp
    obtain ⟨i, hi, hch⟩ := lowWithin_of_walk p hall
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨hDF, hch⟩⟩
  calc (ball F (2 * R) C).card ≤ ∑ i ∈ range (2 * R + 1),
        (F.filter (LowChain F deg d0 i C)).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ i ∈ range (2 * R + 1), (k * d0) ^ i :=
        sum_le_sum fun i _ => card_lowChain_le k hdeg hk i C (hk C hC)
    _ ≤ Bnd k d0 R := sum_pow_le_Bnd k d0 R hkd

open Classical in
/-- `|Bad| ≤ B · Σ_{v heavy} deg v`. -/
theorem bad_card_le [Fintype α] :
    (Bad F deg d0 R).card ≤ Bnd k d0 R * ∑ v ∈ univ.filter (fun v => d0 < deg v), deg v := by
  classical
  set Hv := univ.filter (fun v : α => d0 < deg v)
  set HC := F.filter (Heavy deg d0)
  have hHC : HC.card ≤ ∑ v ∈ Hv, deg v := by
    have h1 : HC ⊆ Hv.biUnion (fun v => F.filter fun C => v ∈ C.vars) := by
      intro C hC
      obtain ⟨hCF, v, hv, hdv⟩ := mem_filter.mp hC
      exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hdv⟩, mem_filter.mpr ⟨hCF, hv⟩⟩
    exact (card_le_card h1).trans (card_biUnion_le.trans (sum_le_sum fun v _ => hdeg v))
  have hsub : Bad F deg d0 R ⊆ HC.biUnion (fun P => (range (2 * R + 1)).biUnion
      (fun i => F.filter (LowChain F deg d0 i P))) := by
    intro C hC
    obtain ⟨hCF, D, hD, hDh⟩ := mem_Bad.mp hC
    obtain ⟨hDF, hC0, hD0, p0, hp0⟩ := mem_ball.mp hD
    let Q : ℕ → Prop := fun j => ∃ (P : Clause α) (hP : P ∈ F), Heavy deg d0 P ∧
      ∃ p : (graphOf F).Walk ⟨C, hCF⟩ ⟨P, hP⟩, p.length = j
    have hQ : ∃ j, Q j := ⟨p0.length, D, hDF, hDh, p0, rfl⟩
    obtain ⟨P, hPF, hPh, p, hpl⟩ := Nat.find_spec hQ
    have hmin : Nat.find hQ ≤ p0.length := Nat.find_min' hQ ⟨D, hDF, hDh, p0, rfl⟩
    have hall : ∀ x ∈ p.support, Heavy deg d0 x.1 → x = ⟨P, hPF⟩ := by
      intro x hx hh
      have h1 : Nat.find hQ ≤ (p.takeUntil x hx).length :=
        Nat.find_min' hQ ⟨x.1, x.2, hh, p.takeUntil x hx, rfl⟩
      have h2 := congrArg SimpleGraph.Walk.length (p.take_spec hx)
      rw [SimpleGraph.Walk.length_append] at h2
      have h3 : (p.dropUntil x hx).length = 0 := by omega
      exact SimpleGraph.Walk.eq_of_length_eq_zero h3
    obtain ⟨i, hi, hch⟩ := lowWithin_of_walk p hall
    refine mem_biUnion.mpr ⟨P, mem_filter.mpr ⟨hPF, hPh⟩, mem_biUnion.mpr
      ⟨i, mem_range.mpr (by omega), mem_filter.mpr ⟨hCF, hch.symm hCF⟩⟩⟩
  calc (Bad F deg d0 R).card ≤ ∑ P ∈ HC, ((range (2 * R + 1)).biUnion
        (fun i => F.filter (LowChain F deg d0 i P))).card :=
        (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _P ∈ HC, Bnd k d0 R := by
        apply sum_le_sum
        intro P hP
        refine card_biUnion_le.trans ((sum_le_sum fun i _ =>
          card_lowChain_le k hdeg hk i P (hk P (mem_filter.mp hP).1)).trans ?_)
        exact sum_pow_le_Bnd k d0 R hkd
    _ = HC.card * Bnd k d0 R := by rw [sum_const, smul_eq_mul]
    _ ≤ (∑ v ∈ Hv, deg v) * Bnd k d0 R := Nat.mul_le_mul_right _ hHC
    _ = _ := Nat.mul_comm _ _

end ObddLB
