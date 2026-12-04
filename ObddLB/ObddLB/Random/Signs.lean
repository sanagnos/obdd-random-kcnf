/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.FullRange

/-!
# Uniformity over signs (paper Remark `rem:signs`)

A random formula is a tuple of supports with a sign map on each support. Every probabilistic
event of the development is determined by the supports. So there is an event of the supports
alone, of probability tending to `1`, on which the conclusions hold for **every** signing.

* `SameSupp w' w`: `w'` and `w` have the same supports, position by position.
  `AllSigns E w`: `E w'` for every `w'` with the supports of `w`.
* `SuppEvent β t0 B R ε₀ w`: index-level expansion of `w`, and `GenEvent β t0 B R ε₀ w'` for
  every `w'` with the supports of `w`. `suppEvent_whp`: it holds with probability tending to
  `1` (the proof of `genEvent_whp`, whose two events read supports only).
* `SuppDense d w`: some set of clause positions has more than `d` times as many positions as
  variables in the union of its supports. On the expansion event it gives `DenseEvent d` for
  every signing (`SuppDense.dense`).
* **`random_kcnf_obdd_size_allsigns`**: paper Theorems `thm:main` and `thm:ext` (i) for every
  signing.
* **`random_kcnf_compile_dense_allsigns`**, **`random_kcnf_compile_above_allsigns`**: paper
  Theorem `thm:threshold` (i) for every signing.
* **`random_kcnf_final_obdd_fps_allsigns`**: paper Theorem `thm:final`, OBDD part, for every
  signing.
-/

open Finset Filter

namespace ObddLB

section Signs

open Classical

variable {n m k : ℕ}

/-- `w'` and `w` have the same supports. -/
def SameSupp (w' w : Fin m → Vendor.Clause n k) : Prop := ∀ i, (w' i).1 = (w i).1

/-- `E` holds for every signing of the supports of `w`. -/
def AllSigns (E : (Fin m → Vendor.Clause n k) → Prop) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ w' : Fin m → Vendor.Clause n k, SameSupp w' w → E w'

lemma SameSupp.supp_eq {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) :
    (fun i => (w' i).1.1) = fun i => (w i).1.1 := funext fun i => by rw [h i]

lemma SameSupp.expFail_iff {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) {β : ℝ}
    {t0 : ℕ} : ExpFail β t0 w' ↔ ExpFail β t0 w := by
  have e := h.supp_eq
  unfold ExpFail
  rw [e]

lemma SameSupp.degW_eq {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) :
    degW w' = degW w := by
  funext v
  unfold degW
  refine congrArg card (filter_congr fun i _ => ?_)
  rw [h i]

lemma SameSupp.heavyInc_eq {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) (d0 : ℕ) :
    heavyInc w' d0 = heavyInc w d0 := by
  unfold heavyInc
  rw [h.degW_eq]

lemma SameSupp.subcrit_iff {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) {δ : ℝ} :
    SubcritEvent δ w' ↔ SubcritEvent δ w := by
  have e : ∀ i, (w' i).1.1 = (w i).1.1 := fun i => by rw [h i]
  simp only [SubcritEvent, e]

/-- Index-level expansion of `w`, and `GenEvent` for every signing of its supports. -/
def SuppEvent (β : ℝ) (t0 B R : ℕ) (ε0 : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ¬ ExpFail β t0 w ∧ AllSigns (GenEvent β t0 B R ε0) w

/-- **The probabilistic inputs, for every signing.** -/
theorem suppEvent_whp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) (β : ℝ) (hβ1 : 1 ≤ β)
    (q : ℕ) (hq : 1 ≤ q) (hβq : (q : ℝ) * (β + 1) + 1 ≤ q * k) (R : ℕ) (ε0 : ℝ)
    (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) :
    ∃ B : ℕ, 1 ≤ B ∧
      Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SuppEvent β ⌊expDeltaQ α β k q * n⌋₊ B R ε0 w then (0:ℝ) else 1))
        atTop (nhds 0) := by
  have hkpos : 0 < k := by omega
  set A := expA α β k with hAdef
  set δ := expDeltaQ α β k q with hδdef
  have hδ0 : 0 < δ := (expDeltaQ_pos_le_one hα.le hβ1 k q).1
  set d0 := d0Of k R α ε0 with hd0def
  set B := Bnd k d0 R with hBdef
  set x := ε0 / (B : ℝ) with hxdef
  obtain ⟨hd01, hx0, hx1, hD2, ha, hr1, hγ⟩ :=
    d0Of_spec k R (by omega) hα hε0 hε1 hd0def (D := (d0 : ℝ) + 1) rfl hxdef
  have hkd : 1 ≤ k * d0 := by
    have := Nat.mul_le_mul (show 1 ≤ k by omega) hd01
    simpa using this
  have hB1 : 1 ≤ B := by
    rw [hBdef, Bnd]
    have := Nat.mul_le_mul (show 1 ≤ 2 * R + 1 by omega) (Nat.one_le_pow (2 * R) _ hkd)
    simpa using this
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB1
  refine ⟨B, hB1, ?_⟩
  have hg : Tendsto (fun n : ℕ => 2 ^ (q + 1) * A ^ q * β / (n : ℝ) + Real.exp (-(x / (4 * k)) * n))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => 2 ^ (q + 1) * A ^ q * β / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have h2 : Tendsto (fun n : ℕ => Real.exp (-(x / (4 * k)) * n)) atTop (nhds 0) := by
      apply Real.tendsto_exp_atBot.comp
      exact Tendsto.const_mul_atTop_of_neg (by
        have : 0 < x / (4 * k) := by positivity
        linarith) tendsto_natCast_atTop_atTop
    have := h1.add h2
    rwa [add_zero] at this
  apply squeeze_zero' (Eventually.of_forall fun n =>
    Vendor.favg_nonneg fun w => by split_ifs <;> norm_num) _ hg
  set N : ℕ := k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ with hNdef
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hnr : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (N : ℝ) = k + 1 + ⌈((d0 : ℝ) + 1) / x⌉₊ := by rw [hNdef]; push_cast; ring
  have c1 := Nat.le_ceil (((d0 : ℝ) + 1) / x)
  have z1 : (0 : ℝ) ≤ ⌈((d0 : ℝ) + 1) / x⌉₊ := Nat.cast_nonneg _
  have hkn : k ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hxn : (d0 : ℝ) + 1 ≤ x * n := by
    have : ((d0 : ℝ) + 1) / x ≤ n := by linarith
    rw [div_le_iff₀ hx0] at this; linarith
  set m := ⌊α * n⌋₊ with hmdef
  have hm : (m : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  set t0 := ⌊δ * n⌋₊ with ht0def
  have ht0le : (t0 : ℝ) ≤ δ * n := Nat.floor_le (by positivity)
  have hpt : ∀ w : Fin m → Vendor.Clause n k,
      (if SuppEvent β t0 B R ε0 w then (0:ℝ) else 1) ≤
        (if ExpFail β t0 w then (1:ℝ) else 0) +
          (if x * n < heavyInc w d0 then (1:ℝ) else 0) := by
    intro w
    by_cases h1 : ExpFail β t0 w
    · rw [ite_eq_left h1]; split_ifs <;> norm_num
    by_cases h2 : x * n < heavyInc w d0
    · rw [ite_eq_left h2]; split_ifs <;> norm_num
    rw [ite_eq_right h1, ite_eq_right h2]
    suffices hH : SuppEvent β t0 B R ε0 w by rw [ite_eq_left hH]; norm_num
    refine ⟨h1, fun w' hw' => ?_⟩
    replace h1 : ¬ ExpFail β t0 w' := fun h => h1 (hw'.expFail_iff.mp h)
    replace h2 : ¬ x * n < heavyInc w' d0 := by rw [hw'.heavyInc_eq]; exact h2
    clear hw'
    revert w'
    intro w h1 h2
    have hF : ∀ C ∈ formulaOf w, C.vars.card ≤ k := fun C hC =>
      (formulaOf_vars_card w C hC).le
    have hbad := bad_card_le (formulaOf w) (degW w) d0 k R (formulaOf_deg_le w) hF hkd
    have hbad' : ((Bad (formulaOf w) (degW w) d0 R).card : ℝ) ≤ ε0 * n := by
      have e1 : ((Bad (formulaOf w) (degW w) d0 R).card : ℝ) ≤ B * heavyInc w d0 := by
        exact_mod_cast hbad
      have e2 : (heavyInc w d0 : ℝ) ≤ x * n := not_lt.mp h2
      have e3 : (B : ℝ) * (x * n) = ε0 * n := by rw [hxdef]; field_simp
      calc _ ≤ (B : ℝ) * heavyInc w d0 := e1
        _ ≤ B * (x * n) := mul_le_mul_of_nonneg_left e2 hBpos.le
        _ = ε0 * n := e3
    exact ⟨formulaOf_expansion (idxExp_of_not_expFail h1), Bad (formulaOf w) (degW w) d0 R,
      fun C hC hCB => ball_card_le_of_not_bad (formulaOf w) (degW w) d0 k R
        (formulaOf_deg_le w) hF hkd C hC hCB, hbad'⟩
  calc Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
        if SuppEvent β t0 B R ε0 w then (0:ℝ) else 1)
      ≤ Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
          (if ExpFail β t0 w then (1:ℝ) else 0) +
            (if x * n < heavyInc w d0 then (1:ℝ) else 0)) := Vendor.favg_mono hpt
    _ = Vendor.favg (fun w : Fin m → Vendor.Clause n k => if ExpFail β t0 w then (1:ℝ) else 0) +
          Vendor.favg (fun w : Fin m → Vendor.Clause n k =>
            if x * n < heavyInc w d0 then (1:ℝ) else 0) := Vendor.favg_add _ _
    _ ≤ 2 ^ (q + 1) * A ^ q * β / n + Real.exp (-(x / (4 * k)) * n) := by
        gcongr
        · exact expFail_prob_le_gen hα.le hβ1 q hq hβq hkn hn0 hm t0 ht0le
        · exact heavy_prob_le hkpos hkn hn0 hα hm d0 hx0 hx1 hD2 ha hr1 hγ hxn



/-- Some set of clause positions has more than `d` times as many positions as variables. -/
def SuppDense (d : ℝ) (w : Fin m → Vendor.Clause n k) : Prop :=
  ∃ I : Finset (Fin m), d * ((I.biUnion fun i => (w i).1.1).card : ℝ) < I.card

lemma SameSupp.suppDense_iff {w' w : Fin m → Vendor.Clause n k} (h : SameSupp w' w) {d : ℝ} :
    SuppDense d w' ↔ SuppDense d w := by
  have e := h.supp_eq
  unfold SuppDense
  rw [e]

/-- On the expansion event a dense set of positions is a dense subfamily of the formula. -/
lemma SuppDense.dense {w : Fin m → Vendor.Clause n k} {β d : ℝ} {t0 : ℕ}
    (hexp : ¬ ExpFail β t0 w) (ht0 : 2 ≤ t0) (hβk : (k : ℝ) < 2 * β) (h : SuppDense d w) :
    DenseEvent d (formulaOf w) := by
  obtain ⟨I, hI⟩ := h
  have hcard := formulaOf_card_of_idxExp (idxExp_of_not_expFail hexp) ht0 hβk
  have hinj : Set.InjOn (fun i => toClause (w i)) (univ : Finset (Fin m)) := by
    rw [← Finset.card_image_iff]
    rw [card_univ, Fintype.card_fin]
    exact hcard
  refine ⟨I.image fun i => toClause (w i), ?_, ?_⟩
  · intro C hC
    obtain ⟨i, -, rfl⟩ := mem_image.mp hC
    exact mem_formulaOf.mpr ⟨i, rfl⟩
  · have hc : (I.image fun i => toClause (w i)).card = I.card :=
      card_image_of_injOn (hinj.mono (by simp))
    have hv : varsOf (I.image fun i => toClause (w i)) = I.biUnion fun i => (w i).1.1 := by
      unfold varsOf
      rw [image_biUnion]
      exact biUnion_congr rfl fun i _ => toClause_vars (w i)
    rw [hc, hv]
    exact hI

/-- When `d n < m`, all `m` positions form a dense set. -/
lemma suppDense_univ {w : Fin m → Vendor.Clause n k} {d : ℝ} (hd : 0 ≤ d)
    (hm : d * n < m) : SuppDense d w := by
  refine ⟨univ, ?_⟩
  have hv : (((univ : Finset (Fin m)).biUnion fun i => (w i).1.1).card : ℝ) ≤ n := by
    have := card_le_univ ((univ : Finset (Fin m)).biUnion fun i => (w i).1.1)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  rw [card_univ, Fintype.card_fin]
  nlinarith

/-- On `GenEvent` at the parameters of the main theorem, `HypEvent` holds. -/
theorem GenEvent.hyp {k t0 B n m : ℕ} {δ : ℝ} {w : Fin m → Vendor.Clause n k} (hk : 3 ≤ k)
    (hB : 1 ≤ B) (ht0 : δ * n - 1 ≤ t0)
    (hρt : ((k : ℝ) * rhoK - 1) / (1 - rhoK) ≤ t0) (hn4 : 4 ≤ δ * n)
    (hnB : 6 * (B : ℝ) ≤ (rhoK - 1 / betaK k) * δ * n)
    (h : GenEvent (betaK k) t0 B (RK k) ((rhoK - 1 / betaK k) * δ / 4) w) :
    HypEvent k t0 B ((rhoK - 1 / betaK k) * δ / (6 * B)) w := by
  obtain ⟨-, -, -, -, -, -, -, p8⟩ := fixed_params hk
  obtain ⟨hexp, Bad, hball, hBad⟩ := h
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  set κ := rhoK - 1 / betaK k with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hnum : κ * δ / 2 * n ≤ κ * t0 - Bad.card := by
    have h1 : κ * (δ * n - 1) ≤ κ * t0 := mul_le_mul_of_nonneg_left ht0 hκ0.le
    have h3 : κ * 4 ≤ κ * (δ * n) := mul_le_mul_of_nonneg_left hn4 hκ0.le
    linarith
  have hθle : κ * δ / (6 * B) * n ≤ (κ * t0 - Bad.card) / (3 * B) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 6 * B)
    linarith
  have hθ1 : 1 ≤ (κ * t0 - Bad.card) / (3 * B) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact ⟨hρt, hB, hexp, Bad, hball, hθle, hθ1⟩

/-- **Theorems `thm:main` and `thm:ext` (i), for every signing.** For `k ≥ 3` and `α > 0`, with
probability tending to `1`, for every signing of the supports: every OBDD(∧) refutation in
every order, and every OBDD(∧, r) refutation, has a line whose OBDD has at least `2^{cn} − 2`
internal nodes. -/
theorem random_kcnf_obdd_size_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (fun w' => SemSizeEvent c w' ∧ SemSizeEventR c w') w then (0:ℝ) else 1))
      atTop (nhds 0) := by
  obtain ⟨p1, p2, -, p4, p5, p6, p7, p8⟩ := fixed_params hk
  have hβq : ((4 : ℕ) : ℝ) * (betaK k + 1) + 1 ≤ (4 : ℕ) * k := by
    rw [betaK]; push_cast; linarith
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le p1.le k 4
  have hβ0 : (0 : ℝ) < betaK k := by linarith
  have hinv0 : (0 : ℝ) < 1 / betaK k := by positivity
  have hκ0 : 0 < rhoK - 1 / betaK k := by linarith
  have hκ1 : rhoK - 1 / betaK k ≤ 1 := by linarith
  have hε0 : 0 < (rhoK - 1 / betaK k) * expDeltaQ α (betaK k) k 4 / 4 := by positivity
  have hε1 : (rhoK - 1 / betaK k) * expDeltaQ α (betaK k) k 4 / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := suppEvent_whp k hk α hα (betaK k) p1.le 4 (by norm_num) hβq (RK k) _
    hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(rhoK - 1 / betaK k) * expDeltaQ α (betaK k) k 4 / (6 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((RK k : ℝ) + 4 + 6 * B / (rhoK - 1 / betaK k)) / expDeltaQ α (betaK k) k 4⌉₊ ?_ hT
  rintro n hn w ⟨-, hG⟩ w' hw'
  have hM : (RK k : ℝ) + 4 + 6 * B / (rhoK - 1 / betaK k) ≤
      expDeltaQ α (betaK k) k 4 * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((RK k : ℝ) + 4 + 6 * B / (rhoK - 1 / betaK k)) /
        expDeltaQ α (betaK k) k 4⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ RK k := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ 6 * B / (rhoK - 1 / betaK k) := by positivity
  have ht0 : expDeltaQ α (betaK k) k 4 * n - 1 ≤ (⌊expDeltaQ α (betaK k) k 4 * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α (betaK k) k 4 * n)
    linarith
  have hnB : 6 * (B : ℝ) ≤ (rhoK - 1 / betaK k) * expDeltaQ α (betaK k) k 4 * n := by
    have h2 := mul_le_mul_of_nonneg_left hM hκ0.le
    have hκne : rhoK - 1 / betaK k ≠ 0 := hκ0.ne'
    have h3 : (rhoK - 1 / betaK k) * (6 * B / (rhoK - 1 / betaK k)) = 6 * B := by
      rw [mul_comm, div_mul_cancel₀ _ hκne]
    nlinarith
  have hH := (hG w' hw').hyp hk hB ht0 (by linarith) (by linarith) hnB
  exact ⟨(hH.size hk).semantic, (hH.sizeR hk).semantic⟩

/-- **Theorem `thm:threshold` (i), for every signing, modulo the dense part.** The hypothesis
is about the supports: with probability tending to `1` some set of clause positions has more
than `d` times as many positions as variables, for a constant `d > 1/(k−1)`. -/
theorem random_kcnf_compile_dense_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (CompileEvent c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨β, q, hβ1, hβk, hβd, hq, hβq⟩ := rate_params hk hd
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv0 : (0 : ℝ) < 1 / β := by positivity
  have hinv1 : 1 / β < 1 := by rw [div_lt_one hβ0]; exact hβ1
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le hβ1.le k q
  obtain ⟨ρ, hρβ, hρ1, hρd⟩ : ∃ ρ : ℝ, 1 / β < ρ ∧ ρ < 1 ∧ ρ < d := by
    have hmin : 1 / β < min 1 d := lt_min hinv1 hβd
    exact ⟨(1 / β + min 1 d) / 2, by linarith,
      by linarith [min_le_left (1 : ℝ) d], by linarith [min_le_right (1 : ℝ) d]⟩
  set R := max 1 (max ⌈((k : ℝ) - β) / (β - 1)⌉₊ ⌈((k : ℝ) * ρ - 1) / (1 - ρ)⌉₊) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRβ : ((k : ℝ) - β) / (β - 1) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hκ0 : 0 < ρ - 1 / β := by linarith
  have hκ1 : ρ - 1 / β ≤ 1 := by linarith
  have hε0 : 0 < (ρ - 1 / β) * expDeltaQ α β k q / 4 := by positivity
  have hε1 : (ρ - 1 / β) * expDeltaQ α β k q / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := suppEvent_whp k hk α hα β hβ1.le q hq hβq R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(ρ - 1 / β) * expDeltaQ α β k q / (6 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ ?_ (whp_and hT hD)
  rintro n hn w ⟨⟨hE, hG⟩, hSD⟩ w' hw' P hP
  have hM : (R : ℝ) + 4 + 6 * B / (ρ - 1 / β) ≤ expDeltaQ α β k q * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4 + 6 * B / (ρ - 1 / β)) / expDeltaQ α β k q⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hR1r : (1 : ℝ) ≤ R := by exact_mod_cast hR1
  have hq0 : (0 : ℝ) ≤ 6 * B / (ρ - 1 / β) := by positivity
  have ht0 : expDeltaQ α β k q * n - 1 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α β k q * n)
    linarith
  have ht02 : 2 ≤ ⌊expDeltaQ α β k q * n⌋₊ := by
    have : (2 : ℝ) ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * expDeltaQ α β k q * n := by
    have h2 := mul_le_mul_of_nonneg_left hM hκ0.le
    have hκne : ρ - 1 / β ≠ 0 := hκ0.ne'
    have h3 : (ρ - 1 / β) * (6 * B / (ρ - 1 / β)) = 6 * B := by
      rw [mul_comm, div_mul_cancel₀ _ hκne]
    nlinarith
  have hE' : ¬ ExpFail β ⌊expDeltaQ α β k q * n⌋₊ w' := fun h => hE (hw'.expFail_iff.mp h)
  obtain ⟨W, hW, hWd⟩ := (hw'.suppDense_iff.mpr hSD).dense hE' ht02 hβk
  have hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card := by
    rw [ObddRDerivation.Builds] at hP
    refine ⟨W, by rw [hP]; exact hW, lt_of_le_of_lt ?_ hWd⟩
    exact mul_le_mul_of_nonneg_right hρd.le (Nat.cast_nonneg _)
  exact (hG w' hw').compile hβ1 hβk hρβ hρ1 hR1 hRβ hRρ hB ht0 (by linarith) (by linarith) hnB
    P hlast

/-- **Theorem `thm:threshold` (i) for `α > 1/(k−1)`, for every signing, with no hypothesis.** -/
theorem random_kcnf_compile_above_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ)
    (hα : 1 / ((k : ℝ) - 1) < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (CompileEvent c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : (0 : ℝ) < 1 / ((k : ℝ) - 1) := by
    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    positivity
  have hα0 : 0 < α := lt_trans h0 hα
  set d := (1 / ((k : ℝ) - 1) + α) / 2 with hd
  have hd1 : 1 / ((k : ℝ) - 1) < d := by rw [hd]; linarith
  have hdα : d < α := by rw [hd]; linarith
  have hd0 : 0 ≤ d := by linarith
  refine random_kcnf_compile_dense_allsigns k hk α hα0 d hd1 ?_
  have hzero : Tendsto (fun n : ℕ => Vendor.favg
      (fun _ : Fin ⌊α * n⌋₊ → Vendor.Clause n k => if True then (0:ℝ) else 1))
      atTop (nhds 0) := by
    simp [Vendor.favg]
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    (E₁ := fun _ _ => True) ⌈1 / (α - d)⌉₊ ?_ hzero
  intro n hn w _
  apply suppDense_univ hd0
  have h1 : 1 / (α - d) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ (by linarith)] at h1
  have := Nat.lt_floor_add_one (α * n)
  nlinarith

/-- **Theorem `thm:final`, OBDD part, for every signing**, modulo FPS Theorem 2.2 (in its own
model) and the dense part (a hypothesis on the supports). -/
theorem random_kcnf_final_obdd_fps_allsigns (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (d : ℝ) (hd : 1 / ((k : ℝ) - 1) < d)
    (hFPS : ∃ δ : ℝ, 0 < δ ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun e : Fin ⌊α * n⌋₊ → Sym (Fin n) k =>
        if FPSEvent δ e then (0:ℝ) else 1)) atTop (nhds 0))
    (hD : Tendsto (fun n : ℕ => Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
      if SuppDense d w then (0:ℝ) else 1)) atTop (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if AllSigns (FinalObddEvent c) w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨δF, hδF, hF⟩ := hFPS
  have hS := subcrit_of_fps k (by omega) α hα.le δF hF
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hinvk : 1 / ((k : ℝ) - 1) < 1 := by rw [div_lt_one hk1]; linarith
  set ρ := max (1 - δF) 0 with hρ
  have hρ0 : 0 ≤ ρ := le_max_right _ _
  have hρ1 : ρ < 1 := max_lt (by linarith) one_pos
  set d' := min d 1 with hd'
  have hd'k : 1 / ((k : ℝ) - 1) < d' := lt_min hd hinvk
  have hd'1 : d' ≤ 1 := min_le_right _ _
  have hd'd : d' ≤ d := min_le_left _ _
  obtain ⟨β, q, hβ1, hβk, hβd, hq, hβq⟩ := rate_params hk hd'k
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv0 : (0 : ℝ) < 1 / β := by positivity
  obtain ⟨hδ0, hδ1⟩ := expDeltaQ_pos_le_one hα.le hβ1.le k q
  set R := max 1 (max ⌈((k : ℝ) - β) / (β - 1)⌉₊ ⌈((k : ℝ) * ρ - 1) / (1 - ρ)⌉₊) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRβ : ((k : ℝ) - β) / (β - 1) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1 _))
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans (le_max_right 1 _))
  have hκ0 : 0 < d' - 1 / β := by linarith
  have hε0 : 0 < (d' - 1 / β) * expDeltaQ α β k q / 4 := by positivity
  have hε1 : (d' - 1 / β) * expDeltaQ α β k q / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := suppEvent_whp k hk α hα β hβ1.le q hq hβq R _ hε0 hε1
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(d' - 1 / β) * expDeltaQ α β k q / (3 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((R : ℝ) + 4) / expDeltaQ α β k q⌉₊ ?_ (whp_and (whp_and hT hS) hD)
  rintro n hn w ⟨⟨⟨hE, hG⟩, hSub⟩, hSD⟩ w' hw'
  have hM : (R : ℝ) + 4 ≤ expDeltaQ α β k q * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((R : ℝ) + 4) / expDeltaQ α β k q⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have ht0 : expDeltaQ α β k q * n - 1 ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDeltaQ α β k q * n)
    linarith
  have ht02 : 2 ≤ ⌊expDeltaQ α β k q * n⌋₊ := by
    have : (2 : ℝ) ≤ (⌊expDeltaQ α β k q * n⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have hE' : ¬ ExpFail β ⌊expDeltaQ α β k q * n⌋₊ w' := fun h => hE (hw'.expFail_iff.mp h)
  obtain ⟨W, hW, hWd⟩ := (hw'.suppDense_iff.mpr hSD).dense hE' ht02 hβk
  have hDense : DenseEvent d' (formulaOf w') := by
    refine ⟨W, hW, lt_of_le_of_lt ?_ hWd⟩
    exact mul_le_mul_of_nonneg_right hd'd (Nat.cast_nonneg _)
  have hsub := (hw'.subcrit_iff.mpr hSub).herDens (show 1 ≤ k by omega)
  exact (hG w' hw').final hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ hB hβd ht0 (by linarith) (by linarith)
    hsub hDense

end Signs

end ObddLB
