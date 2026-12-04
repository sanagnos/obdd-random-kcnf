/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Redundancy
import ObddLB.Random.Signs

/-!
# Below the orientability threshold every clause is essential (paper Corollary `cor:essential`)

A clause `C` of `F` is *essential* if the other clauses do not imply it: some assignment
satisfies every clause of `F` other than `C` and falsifies `C`.

* `essential_of_expansion`: the deterministic statement. Let `F` be a family of proper clauses
  on exactly `k ≥ 2` variables each, with expansion at rate `β > k/2` up to `t0` clauses and
  hereditary density at most `ρ`, where `0 ≤ ρ ≤ 1` and `ρ (t0 + k − 1) < t0`. Then every
  clause of `F` is essential.

  Proof. If `F ∖ {C}` implied `C`, Lemma R (`lemmaR`) would give `T ⊆ F ∖ {C}` with
  `|T| ≥ t0` and `|vars T| ≤ |T| + k − 1`. Then `|T| ≤ ρ |vars T| ≤ ρ (|T| + k − 1)`, which
  contradicts `ρ (t0 + k − 1) < t0` because `ρ ≤ 1` and `|T| ≥ t0`.

* `EssentialEvent w`: for every clause position `i` some assignment falsifies clause `i` and
  satisfies the clause at every other position. (Stated by positions, so it also says that
  the clauses at different positions are different.)

* **`random_kcnf_essential_fps_allsigns`**: for `k ≥ 3` and `α > 0`, if the conclusion of
  FPS Theorem 2.2 holds at density `α` in its own model (the hypothesis of
  `random_kcnf_final_obdd_fps`; see `Random/FPS.lean`), then with probability tending to `1`,
  for every signing of the supports, `EssentialEvent` holds. No dense-part hypothesis is used.
* `random_kcnf_essential_fps`: the same for the formula as drawn.

The events used are: expansion at rate `β = k − 5/4` up to `⌊δ n⌋` clauses (from
`suppEvent_whp`; it reads supports only), and `SubcritEvent` (from `subcrit_of_fps`; it reads
supports only). No existing statement is changed.
-/

open Finset Filter

namespace ObddLB

/-- **Every clause is essential (deterministic).** Under expansion at rate `β > k/2` up to
`t0` clauses and hereditary density at most `ρ`, with `0 ≤ ρ ≤ 1` and `ρ (t0 + k − 1) < t0`,
for every clause `C` of `F` some assignment satisfies `F ∖ {C}` and falsifies `C`. -/
theorem essential_of_expansion {α : Type*} [DecidableEq α] {F : Finset (Clause α)} (k : ℕ)
    (hk2 : 2 ≤ k) (hproper : ∀ C ∈ F, C.Proper) (hk : ∀ C ∈ F, C.vars.card = k)
    (β : ℝ) (t0 : ℕ) (hβk : (k : ℝ) < 2 * β)
    (hexp : ∀ T ⊆ F, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ))
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρt : ρ * ((t0 : ℝ) + k - 1) < t0)
    (hden : ∀ T ⊆ F, (T.card : ℝ) ≤ ρ * ((varsOf T).card : ℝ))
    {C : Clause α} (hC : C ∈ F) :
    ∃ z, CNFSat z (F.erase C) ∧ ¬ C.Sat z := by
  by_contra hno
  have himp : ∀ z, CNFSat z (F.erase C) → C.Sat z := fun z hz => by
    by_contra hCz
    exact hno ⟨z, hz, hCz⟩
  obtain ⟨T, hT, ht, hv⟩ := lemmaR k hk2 hproper hk β t0 hβk hexp (erase_subset C F) hC
    (notMem_erase C F) himp
  have hd := hden T (hT.trans (erase_subset C F))
  have hv' : ((varsOf T).card : ℝ) ≤ T.card + k - 1 := by
    have : ((varsOf T).card : ℝ) + 1 ≤ T.card + k := by exact_mod_cast hv
    linarith
  have ht' : (t0 : ℝ) ≤ T.card := by exact_mod_cast ht
  have h1 := mul_le_mul_of_nonneg_left hv' hρ0
  have h2 := mul_le_mul_of_nonneg_right hρ1 (by linarith : (0 : ℝ) ≤ (T.card : ℝ) - t0)
  nlinarith

section Essential

open Classical

variable {n m k : ℕ}

/-- For every clause position `i`, some assignment falsifies the clause at position `i` and
satisfies the clause at every other position. -/
def EssentialEvent (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ i : Fin m, ∃ z : Fin n → Bool,
    (∀ j : Fin m, j ≠ i → (toClause (w j)).Sat z) ∧ ¬ (toClause (w i)).Sat z

/-- **Every clause is essential, for every signing, modulo FPS Theorem 2.2 (in its own
model).** For `k ≥ 3` and `α > 0`: if in `H*_{n,⌊αn⌋,k}`, for some `δ > 0`, with probability
tending to `1` every nonempty vertex set `V` contains fewer than `(1−δ)|V|` edges, then with
probability tending to `1`, for every signing of the supports and every clause position `i`,
some assignment falsifies clause `i` and satisfies every other clause. -/
theorem random_kcnf_essential_fps_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (hFPS : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun e : Fin ⌊α * n⌋₊ → Sym (Fin n) k =>
        if FPSEvent δ e then (0:ℝ) else 1)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns EssentialEvent w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨δF, hδF, hF⟩ := hFPS
  have hS := subcrit_of_fps k (by omega) α hα.le δF hF
  obtain ⟨p1, p2, -, -, -, -, -, -⟩ := fixed_params hk
  have hβq : ((4 : ℕ) : ℝ) * (betaK k + 1) + 1 ≤ (4 : ℕ) * k := by
    rw [betaK]; push_cast; linarith
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le p1.le k 4
  set ρ := max (1 - δF) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt (by linarith) one_pos
  have h1ρ : (0 : ℝ) < 1 - ρ := by linarith
  obtain ⟨B, -, hT⟩ := suppEvent_whp k hk α hα (betaK k) p1.le 4 (by norm_num) hβq 0 1
    one_pos le_rfl
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((k : ℝ) / (1 - ρ) + 3) / expDeltaQ α (betaK k) k 4⌉₊ ?_ (whp_and hT hS)
  rintro n hn w ⟨⟨hE, hG⟩, hSub⟩ w' hw'
  have hM : (k : ℝ) / (1 - ρ) + 3 ≤ expDeltaQ α (betaK k) k 4 * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((k : ℝ) / (1 - ρ) + 3) / expDeltaQ α (betaK k) k 4⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hfl : expDeltaQ α (betaK k) k 4 * n - 1 ≤ (⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α (betaK k) k 4 * n)
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) / (1 - ρ) := by positivity
  have ht02 : 2 ≤ ⌊expDeltaQ α (betaK k) k 4 * n⌋₊ := by
    have : (2 : ℝ) ≤ (⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  -- the scale of Lemma R: `ρ (t0 + k − 1) < t0`
  have hρt : ρ * ((⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) + k - 1) <
      (⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) := by
    have h1 : (k : ℝ) / (1 - ρ) ≤ (⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) - 2 := by linarith
    rw [div_le_iff₀ h1ρ] at h1
    have h2 : ρ * (k : ℝ) ≤ k := mul_le_of_le_one_left (Nat.cast_nonneg k) hρ1.le
    nlinarith
  have hE' : ¬ ExpFail (betaK k) ⌊expDeltaQ α (betaK k) k 4 * n⌋₊ w' :=
    fun h => hE (hw'.expFail_iff.mp h)
  -- the clauses at different positions are different
  have hcard := formulaOf_card_of_idxExp (idxExp_of_not_expFail hE') ht02 p2
  have hinj : Set.InjOn (fun i => toClause (w' i)) (univ : Finset (Fin ⌊α * n⌋₊)) := by
    rw [← Finset.card_image_iff, card_univ, Fintype.card_fin]
    exact hcard
  have hsub := (hw'.subcrit_iff.mpr hSub).herDens (show 1 ≤ k by omega)
  intro i
  obtain ⟨z, hz, hzC⟩ := essential_of_expansion k (by omega) (formulaOf_proper w')
    (formulaOf_vars_card w') (betaK k) _ p2 (hG w' hw').1 ρ hρ0 hρ1.le hρt hsub
    (mem_formulaOf.mpr ⟨i, rfl⟩)
  refine ⟨z, fun j hj => hz _ (mem_erase.mpr ⟨fun h => hj ?_, mem_formulaOf.mpr ⟨j, rfl⟩⟩),
    hzC⟩
  exact hinj (mem_coe.mpr (mem_univ j)) (mem_coe.mpr (mem_univ i)) h

/-- `random_kcnf_essential_fps_allsigns` for the formula as drawn. -/
theorem random_kcnf_essential_fps (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (hFPS : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun e : Fin ⌊α * n⌋₊ → Sym (Fin n) k =>
        if FPSEvent δ e then (0:ℝ) else 1)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if EssentialEvent w then (0:ℝ) else 1)) atTop (nhds 0) :=
  whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k) 0
    (fun _ _ w hw => hw w fun _ => rfl) (random_kcnf_essential_fps_allsigns k hk α hα hFPS)

end Essential

end ObddLB
