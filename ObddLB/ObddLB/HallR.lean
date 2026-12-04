/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Residual
import ObddLB.Steiner
import ObddLB.Arith

/-!
# Hall's condition for the residual family `R(S)`

The core of Lemma A. A minimal Hall violator `U ⊆ R(S)` would give:
- a connected family `Mt ⊆ S` of `X + g` clauses on at most `X + k g − 1`
  variables, with `X ≥ 1`;
- `g` touched gadgets as terminals, which are pairwise far apart (Steiner:
  `X ≥ R g` once `g ≥ 2`).

Expansion or hereditary density then gives a contradiction (`arith_core`).
-/

open Finset

namespace ObddLB

variable {α : Type*} [DecidableEq α]

/-- Walk-connectivity inside `M` from the cut condition. -/
lemma walk_conn_of_cut {V : Type*} [DecidableEq V] (G : SimpleGraph V) (M : Finset V)
    (hcut : ∀ A ⊆ M, A.Nonempty → A ≠ M → ∃ x ∈ A, ∃ y ∈ M \ A, G.Adj x y) :
    ∀ u ∈ M, ∀ w ∈ M, ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ M := by
  classical
  intro u hu
  set A := M.filter (fun w => ∃ p : G.Walk u w, ∀ x ∈ p.support, x ∈ M) with hA
  have huA : u ∈ A := by
    rw [hA, mem_filter]
    exact ⟨hu, SimpleGraph.Walk.nil, by simp [hu]⟩
  have hAM : A = M := by
    by_contra hne
    obtain ⟨x, hxA, y, hyMA, hxy⟩ := hcut A (filter_subset _ _) ⟨u, huA⟩ hne
    rw [hA, mem_filter] at hxA
    obtain ⟨hxM, p, hp⟩ := hxA
    rw [mem_sdiff] at hyMA
    apply hyMA.2
    rw [hA, mem_filter]
    refine ⟨hyMA.1, p.concat hxy, ?_⟩
    intro z hz
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
    rcases hz with hz | rfl
    · exact hp z hz
    · exact hyMA.1
  intro w hw
  have : w ∈ A := hAM ▸ hw
  rw [hA, mem_filter] at this
  exact this.2


/-- Splitting a Hall violator along a variable-disjoint partition gives a smaller violator. -/
lemma split_viol {ι : Type*} [DecidableEq ι] (V : ι → Finset α) (U U1 : Finset ι)
    (hU1 : U1 ⊆ U) (hviol : (U.biUnion V).card < U.card)
    (hdisj : Disjoint (U1.biUnion V) ((U \ U1).biUnion V)) :
    (U1.biUnion V).card < U1.card ∨ ((U \ U1).biUnion V).card < (U \ U1).card := by
  have hU : U = U1 ∪ (U \ U1) := (union_sdiff_of_subset hU1).symm
  have hcardU : U.card = U1.card + (U \ U1).card := by
    rw [card_sdiff_of_subset hU1]; have := card_le_card hU1; omega
  have hv : (U.biUnion V).card = (U1.biUnion V).card + ((U \ U1).biUnion V).card := by
    conv_lhs => rw [hU]
    rw [Finset.union_biUnion, card_union_of_disjoint hdisj]
  omega

variable {S : Finset (Clause α)} {r R : ℕ} {gad : Fin r → Clause α} {a b : Fin r → α}
  {hgadS : ∀ i, gad i ∈ S}

/-- A subfamily of `R(S)` consisting only of units is never a Hall violator:
distinct units carry distinct variables. -/
lemma units_noviol (hproper : ∀ C ∈ S, C.Proper) (hsep : Separated S R gad hgadS)
    (hR1 : 1 ≤ R) (W : Finset (RIdx α r)) (hW : W ⊆ RU gad a b S)
    (hinr : ∀ x ∈ W, x.isRight) :
    W.card ≤ (W.biUnion fun x => (rcl a b x).vars).card := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp
  -- a default variable
  have hx0' := hinr x0 hx0
  obtain ⟨i0, l0⟩ := x0.getRight (by simpa using hx0')
  let f : RIdx α r → α := fun x => match x with
    | Sum.inl _ => l0.1
    | Sum.inr (_, l) => l.1
  apply card_le_card_of_injOn f
  · intro x hx
    have hxr := hinr x hx
    rcases x with D | ⟨i, l⟩
    · simp at hxr
    · simp only [Finset.mem_coe, mem_biUnion]
      exact ⟨Sum.inr (i, l), hx, by rw [rcl_inr_vars]; exact mem_singleton_self _⟩
  · intro x hx y hy hxy
    have hxr := hinr x hx
    have hyr := hinr y hy
    rcases x with D | ⟨i, l⟩
    · simp at hxr
    rcases y with D' | ⟨j, l'⟩
    · simp at hyr
    simp only [f] at hxy
    have hxm := (mem_RU_inr).mp (hW hx)
    have hym := (mem_RU_inr).mp (hW hy)
    by_cases hij : i = j
    · subst hij
      have := hproper (gad i) (hgadS i) l hxm.1 l' hym.1 hxy
      rw [this]
    · exfalso
      exact hsep.vars_disjoint hR1 hij (mem_vars.mpr ⟨l, hxm.1, rfl⟩)
        (mem_vars.mpr ⟨l', hym.1, hxy.symm⟩)

/-- **Hall's condition for the residual family** (core of Lemma A). -/
theorem rHall (k : ℕ) (hproper : ∀ C ∈ S, C.Proper) (hk : ∀ C ∈ S, C.vars.card = k)
    (β ρ : ℝ) (t0 : ℕ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hexp : ∀ T ⊆ S, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (hdens : ∀ T ⊆ S, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    (ha : ∀ i, a i ∈ (gad i).vars) (hb : ∀ i, b i ∈ (gad i).vars)
    (hsep : Separated S R gad hgadS) :
    ∀ W ⊆ RU gad a b S, W.card ≤ (W.biUnion fun x => (rcl a b x).vars).card := by
  classical
  set vr : RIdx α r → Finset α := fun x => (rcl a b x).vars with hvr
  by_contra hcon
  push Not at hcon
  obtain ⟨W0, hW0, hW0v⟩ := hcon
  set Viol := (RU gad a b S).powerset.filter (fun W => (W.biUnion vr).card < W.card) with hViol
  have hVne : Viol.Nonempty := ⟨W0, by rw [hViol, mem_filter, mem_powerset]; exact ⟨hW0, hW0v⟩⟩
  obtain ⟨U, hUV, hUmin⟩ := Viol.exists_min_image Finset.card hVne
  rw [hViol, mem_filter, mem_powerset] at hUV
  obtain ⟨hUsub, hUviol⟩ := hUV
  have hmin : ∀ W ⊆ RU gad a b S, (W.biUnion vr).card < W.card → U.card ≤ W.card := by
    intro W hW hWv
    exact hUmin W (by rw [hViol, mem_filter, mem_powerset]; exact ⟨hW, hWv⟩)
  -- (P2) a minimal violator cannot split along a variable-disjoint partition
  have hP2 : ∀ U1 ⊆ U, U1.Nonempty → (U \ U1).Nonempty →
      ¬ Disjoint (U1.biUnion vr) ((U \ U1).biUnion vr) := by
    intro U1 hU1 hne1 hne2 hdisj
    rcases split_viol vr U U1 hU1 hUviol hdisj with h | h
    · have h1 := hmin U1 (hU1.trans hUsub) h
      have h2 : U1.card < U.card := by
        apply card_lt_card
        refine ⟨hU1, fun hsub => ?_⟩
        obtain ⟨x, hx⟩ := hne2
        rw [mem_sdiff] at hx
        exact hx.2 (hsub hx.1)
      omega
    · have h1 := hmin (U \ U1) (sdiff_subset.trans hUsub) h
      have h2 : (U \ U1).card < U.card := by
        apply card_lt_card
        refine ⟨sdiff_subset, fun hsub => ?_⟩
        obtain ⟨x, hx⟩ := hne1
        have := hsub (hU1 hx)
        rw [mem_sdiff] at this
        exact this.2 hx
      omega
  -- inl / inr split
  set Ul := U.filter (fun x => x.isLeft = true) with hUl
  set Ur := U.filter (fun x => ¬ x.isLeft = true) with hUr
  set X := Ul.card with hXdef
  set u := Ur.card with hudef
  have hUcard : U.card = X + u := (card_filter_add_card_filter_not (s := U) _).symm
  have hX1 : 1 ≤ X := by
    by_contra h0
    push Not at h0
    have hUl0 : Ul = ∅ := card_eq_zero.mp (by omega)
    have := units_noviol (hgadS := hgadS) hproper hsep hR1 U hUsub (by
      intro x hx
      by_contra hl
      have hxl : x.isLeft = true := by simpa using hl
      have : x ∈ Ul := by rw [hUl, mem_filter]; exact ⟨hx, hxl⟩
      rw [hUl0] at this
      exact absurd this (notMem_empty x))
    have hu : u = U.card := by omega
    simp only [hvr] at hUviol
    omega
  -- touched gadgets and the original family
  set G := U.biUnion (touch a b) with hG
  set g := G.card with hgdef
  set Mt := Ul.image (orig gad) ∪ G.image gad with hMt
  have hMtS : Mt ⊆ S := by
    intro C hC
    rw [hMt, mem_union, mem_image, mem_image] at hC
    rcases hC with ⟨x, hx, rfl⟩ | ⟨i, _, rfl⟩
    · exact orig_mem hgadS (hUsub (mem_filter.mp hx).1)
    · exact hgadS i
  have hMtcard : Mt.card = X + g := by
    rw [hMt, card_union_of_disjoint]
    · congr 1
      · apply card_image_of_injOn
        intro x hx y hy hxy
        have hxl := (mem_filter.mp hx).2
        have hyl := (mem_filter.mp hy).2
        rcases x with D | ⟨i, l⟩
        · rcases y with D' | ⟨j, l'⟩
          · simp only [orig] at hxy; rw [hxy]
          · simp at hyl
        · simp at hxl
      · exact card_image_of_injective _ hsep.injective
    · rw [disjoint_left]
      intro C hC1 hC2
      rw [mem_image] at hC1 hC2
      obtain ⟨x, hx, rfl⟩ := hC1
      obtain ⟨i, _, hi⟩ := hC2
      have hxU := hUsub (mem_filter.mp hx).1
      have hxl := (mem_filter.mp hx).2
      rcases x with D | ⟨j, l⟩
      · have := (mem_RU_inl.mp hxU).2
        exact this (mem_image.mpr ⟨i, mem_univ _, hi⟩)
      · simp at hxl
  have hVt : (varsOf Mt).card + 1 ≤ X + k * g := by
    set A := U.biUnion vr with hA
    have hsub : varsOf Mt ⊆ A ∪ G.biUnion (fun i => (gad i).vars \ A) := by
      intro v hv
      rw [varsOf, mem_biUnion] at hv
      obtain ⟨C, hC, hvC⟩ := hv
      by_cases hvA : v ∈ A
      · exact mem_union_left _ hvA
      apply mem_union_right
      rw [mem_biUnion]
      rw [hMt, mem_union, mem_image, mem_image] at hC
      rcases hC with ⟨x, hx, rfl⟩ | ⟨i, hi, rfl⟩
      · have hxU := (mem_filter.mp hx).1
        have hv2 := orig_vars_sub (gad := gad) (a := a) (b := b) ha hb hvC
        rw [mem_union] at hv2
        rcases hv2 with h | h
        · exact absurd (mem_biUnion.mpr ⟨x, hxU, h⟩) hvA
        · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp h
          exact ⟨i, mem_biUnion.mpr ⟨x, hxU, hi⟩, mem_sdiff.mpr ⟨hvi, hvA⟩⟩
      · exact ⟨i, hi, mem_sdiff.mpr ⟨hvC, hvA⟩⟩
    have h1 : (varsOf Mt).card ≤ A.card + ∑ i ∈ G, ((gad i).vars \ A).card :=
      (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have h2 : ∀ i ∈ G,
        ((gad i).vars \ A).card + (Ur.filter (fun x => i ∈ touch a b x)).card ≤ k := by
      intro i hiG
      have hcard : ((gad i).vars \ A).card + ((gad i).vars ∩ A).card = k := by
        rw [card_sdiff_add_card_inter]; exact hk _ (hgadS i)
      have hle : (Ur.filter (fun x => i ∈ touch a b x)).card ≤ ((gad i).vars ∩ A).card := by
        apply card_le_card_of_injOn (fun x => Sum.elim (fun _ => a i) (fun p => p.2.1) x)
        · intro x hx
          rw [Finset.mem_coe, mem_filter] at hx
          obtain ⟨hxUr, hxi⟩ := hx
          obtain ⟨hxU, hxl⟩ := mem_filter.mp hxUr
          rcases x with D | ⟨j, l⟩
          · simp at hxl
          · simp only [touch, mem_singleton] at hxi
            subst hxi
            have hm := mem_RU_inr.mp (hUsub hxU)
            simp only [Sum.elim_inr, Finset.mem_coe, mem_inter]
            refine ⟨mem_vars.mpr ⟨l, hm.1, rfl⟩, mem_biUnion.mpr ⟨_, hxU, ?_⟩⟩
            simp [hvr, rcl_inr_vars]
        · intro x hx y hy hxy
          rw [Finset.mem_coe, mem_filter] at hx hy
          obtain ⟨hxUr, hxi⟩ := hx
          obtain ⟨hyUr, hyi⟩ := hy
          obtain ⟨hxU, hxl⟩ := mem_filter.mp hxUr
          obtain ⟨hyU, hyl⟩ := mem_filter.mp hyUr
          rcases x with D | ⟨j, l⟩
          · simp at hxl
          rcases y with D' | ⟨j', l'⟩
          · simp at hyl
          simp only [touch, mem_singleton] at hxi hyi
          subst hxi; subst hyi
          simp only [Sum.elim_inr] at hxy
          have hm := mem_RU_inr.mp (hUsub hxU)
          have hm' := mem_RU_inr.mp (hUsub hyU)
          rw [hproper (gad i) (hgadS i) l hm.1 l' hm'.1 hxy]
      omega
    have h3 : ∑ i ∈ G, (Ur.filter (fun x => i ∈ touch a b x)).card = u := by
      simp_rw [card_filter]
      rw [sum_comm, hudef, card_eq_sum_ones]
      apply sum_congr rfl
      intro x hx
      obtain ⟨hxU, hxl⟩ := mem_filter.mp hx
      rcases x with D | ⟨j, l⟩
      · simp at hxl
      · have hjG : j ∈ G := mem_biUnion.mpr ⟨_, hxU, by simp [touch]⟩
        simp only [touch, mem_singleton]
        rw [sum_ite_eq' G j (fun _ => 1)]
        simp [hjG]
    have h4 : A.card + 1 ≤ X + u := by
      have := hUviol
      simp only [hA] at *
      omega
    have h5 : ∑ i ∈ G, ((gad i).vars \ A).card + u ≤ k * g := by
      rw [← h3, ← sum_add_distrib]
      calc ∑ i ∈ G, (((gad i).vars \ A).card + (Ur.filter (fun x => i ∈ touch a b x)).card)
          ≤ ∑ _i ∈ G, k := sum_le_sum h2
        _ = k * g := by rw [sum_const, smul_eq_mul, mul_comm]
    omega
  have horigMt : ∀ x ∈ U, orig gad x ∈ Mt := by
    intro x hx
    rcases x with D | ⟨i, l⟩
    · rw [hMt]
      exact mem_union_left _ (mem_image.mpr ⟨_, mem_filter.mpr ⟨hx, rfl⟩, rfl⟩)
    · rw [hMt]
      apply mem_union_right
      exact mem_image.mpr ⟨i, mem_biUnion.mpr ⟨_, hx, by simp [touch]⟩, rfl⟩
  have htouchrel : ∀ i ∈ G, ∃ x ∈ U, orig gad x = gad i ∨
      (orig gad x ≠ gad i ∧ ∃ v, v ∈ (orig gad x).vars ∧ v ∈ (gad i).vars) := by
    intro i hi
    obtain ⟨x, hxU, hix⟩ := mem_biUnion.mp hi
    refine ⟨x, hxU, ?_⟩
    rcases x with D | ⟨j, l⟩
    · right
      refine ⟨fun h => (mem_RU_inl.mp (hUsub hxU)).2 (mem_image.mpr ⟨i, mem_univ _, h.symm⟩), ?_⟩
      obtain ⟨v, h1, h2⟩ := touch_share ha hb hix
      exact ⟨v, h1, h2⟩
    · left
      simp only [touch, mem_singleton] at hix
      simp [orig, hix]
  have hst : 2 ≤ g → R * g ≤ X := by
    intro hg2
    let Ms : Finset (S : Set (Clause α)) := Mt.subtype (fun C => C ∈ (S : Set (Clause α)))
    let Ts : Finset (S : Set (Clause α)) :=
      (G.image gad).subtype (fun C => C ∈ (S : Set (Clause α)))
    have hTsMs : Ts ⊆ Ms := by
      intro x hx
      simp only [Ts, Ms, mem_subtype] at hx ⊢
      rw [hMt]; exact mem_union_right _ hx
    have hMscard : Ms.card = X + g := by
      simp only [Ms]
      rw [card_subtype, filter_true_of_mem (fun C hC => by simpa using hMtS hC)]
      exact hMtcard
    have hTscard : Ts.card = g := by
      simp only [Ts]
      rw [card_subtype, filter_true_of_mem (fun C hC => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hC
        simpa using hgadS i)]
      exact card_image_of_injective _ hsep.injective
    have hsep' : ∀ s ∈ Ts, ∀ s' ∈ Ts, s ≠ s' →
        ∀ q : (graphOf S).Walk s s', 2 * R + 1 ≤ q.length := by
      intro s hs s' hs' hne q
      simp only [Ts, mem_subtype, mem_image] at hs hs'
      obtain ⟨i, _, hi⟩ := hs
      obtain ⟨j, _, hj⟩ := hs'
      have hij : i ≠ j := by
        intro h; apply hne; apply Subtype.ext; rw [← hi, ← hj, h]
      have := hsep i j hij (q.copy (Subtype.ext hi.symm) (Subtype.ext hj.symm))
      rwa [SimpleGraph.Walk.length_copy] at this
    have hcut : ∀ A ⊆ Ms, A.Nonempty → A ≠ Ms →
        ∃ x ∈ A, ∃ y ∈ Ms \ A, (graphOf S).Adj x y := by
      intro A hAM hAne hAneq
      by_contra hno
      push Not at hno
      let A' : Finset (Clause α) := A.map (Function.Embedding.subtype _)
      have memA' : ∀ C, C ∈ A' ↔ ∃ x ∈ A, x.1 = C := by
        intro C; simp [A']
      have hnoshare : ∀ C ∈ A', ∀ D ∈ Mt, D ∉ A' → ∀ v, v ∈ C.vars → v ∈ D.vars → False := by
        intro C hC D hD hDA v hvC hvD
        obtain ⟨x, hxA, rfl⟩ := (memA' C).mp hC
        have hDS := hMtS hD
        have hne : x.1 ≠ D := fun h => hDA (h ▸ hC)
        have hyMA : (⟨D, hDS⟩ : (S : Set (Clause α))) ∈ Ms \ A := by
          rw [mem_sdiff]
          refine ⟨by simp only [Ms, mem_subtype]; exact hD,
            fun h => hDA ((memA' D).mpr ⟨_, h, rfl⟩)⟩
        apply hno x hxA _ hyMA
        exact graphOf_adj x.2 hDS hne hvC hvD
      let U1 := U.filter (fun x => orig gad x ∈ A')
      have hdisj : Disjoint (U1.biUnion vr) ((U \ U1).biUnion vr) := by
        rw [disjoint_left]
        intro v hv1 hv2
        obtain ⟨x, hx1, hvx⟩ := mem_biUnion.mp hv1
        obtain ⟨y, hy2, hvy⟩ := mem_biUnion.mp hv2
        obtain ⟨hxU, hxA⟩ := mem_filter.mp hx1
        obtain ⟨hyU, hyU1⟩ := mem_sdiff.mp hy2
        have hyA : orig gad y ∉ A' := fun h => hyU1 (mem_filter.mpr ⟨hyU, h⟩)
        exact hnoshare _ hxA _ (horigMt y hyU) hyA v (rcl_vars_sub hgadS (hUsub hxU) hvx)
          (rcl_vars_sub hgadS (hUsub hyU) hvy)
      by_cases hU1e : U1 = ∅
      · obtain ⟨⟨C, hCS⟩, hCA⟩ := hAne
        have hCMt : C ∈ Mt := by
          have := hAM hCA; simpa only [Ms, mem_subtype] using this
        have hCA' : C ∈ A' := (memA' C).mpr ⟨_, hCA, rfl⟩
        have hCMt' := hCMt
        rw [hMt, mem_union, mem_image, mem_image] at hCMt'
        rcases hCMt' with ⟨x, hx, hxC⟩ | ⟨i, hi, hiC⟩
        · have : x ∈ U1 := mem_filter.mpr ⟨(mem_filter.mp hx).1, hxC ▸ hCA'⟩
          rw [hU1e] at this; exact notMem_empty _ this
        · obtain ⟨x, hxU, hx⟩ := htouchrel i hi
          have hxA : orig gad x ∉ A' := fun h => by
            have : x ∈ U1 := mem_filter.mpr ⟨hxU, h⟩
            rw [hU1e] at this; exact notMem_empty _ this
          rcases hx with h | ⟨_, v, hv1, hv2⟩
          · exact hxA (h ▸ hiC ▸ hCA')
          · exact hnoshare _ hCA' _ (horigMt x hxU) hxA v (hiC ▸ hv2) hv1
      by_cases hU2e : U \ U1 = ∅
      · have hex : ∃ y ∈ Ms, y ∉ A := by
          by_contra h; push Not at h; exact hAneq (Subset.antisymm hAM h)
        obtain ⟨⟨C, hCS⟩, hCMs, hCA⟩ := hex
        have hCMt : C ∈ Mt := by simpa only [Ms, mem_subtype] using hCMs
        have hCA' : C ∉ A' := by
          intro h
          obtain ⟨y, hyA, hyC⟩ := (memA' C).mp h
          have : y = ⟨C, hCS⟩ := Subtype.ext hyC
          exact hCA (this ▸ hyA)
        have hinU1 : ∀ x ∈ U, x ∈ U1 := by
          intro x hx
          by_contra hn
          have : x ∈ U \ U1 := mem_sdiff.mpr ⟨hx, hn⟩
          rw [hU2e] at this; exact notMem_empty _ this
        have hCMt' := hCMt
        rw [hMt, mem_union, mem_image, mem_image] at hCMt'
        rcases hCMt' with ⟨x, hx, hxC⟩ | ⟨i, hi, hiC⟩
        · exact hCA' (hxC ▸ (mem_filter.mp (hinU1 x (mem_filter.mp hx).1)).2)
        · obtain ⟨x, hxU, hx⟩ := htouchrel i hi
          have hxA : orig gad x ∈ A' := (mem_filter.mp (hinU1 x hxU)).2
          rcases hx with h | ⟨_, v, hv1, hv2⟩
          · exact hCA' (hiC ▸ h ▸ hxA)
          · exact hnoshare _ hxA _ hCMt hCA' v hv1 (hiC ▸ hv2)
      exact hP2 U1 (filter_subset _ _) (nonempty_iff_ne_empty.mpr hU1e)
        (nonempty_iff_ne_empty.mpr hU2e) hdisj
    have hconn := walk_conn_of_cut (graphOf S) Ms hcut
    have hS := steiner (graphOf S) Ms Ts hTsMs hconn R hsep' (by rw [hTscard]; exact hg2)
    rw [hTscard, card_sdiff_of_subset hTsMs, hMscard, hTscard] at hS
    have : X + g - g = X := by omega
    rw [this] at hS
    exact hS
  exact arith_core X g k t0 R Mt.card ((varsOf Mt).card) β ρ hβ1 hβk hρ0 hρ1 hRβ hRρ ht0
    hMtcard (by
      have : ((varsOf Mt).card : ℝ) + 1 ≤ X + k * g := by exact_mod_cast hVt
      linarith)
    (fun h => hexp Mt hMtS h) (hdens Mt hMtS) hX1 hst

end ObddLB
