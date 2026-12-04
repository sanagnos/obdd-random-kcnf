/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.BallEvent
import ObddLB.Random.Dense
import ObddLB.Random.Derivation

/-!
# Compilation of random `k`-CNFs (paper Corollary `cor:compile`, second part)

* `whp_and`, `whp_mono`: two events that hold with probability tending to `1` hold together
  with probability tending to `1`; an event implied by one, for large `n`, does too.
* `GenEvent β t0 B R ε₀ w`: `BallEvent` with a free expansion rate `β` (`BallEvent` is the case
  `β = k − 5/4`).
* `GenEvent.compile`: **deterministic assembly.** On `GenEvent β t0 B R ((ρ − 1/β)δ/4)`, with
  `t0 ≥ δ n − 1` and `n` large, every OBDD(∧, r) derivation whose last label contains a
  subfamily of density `> ρ` has a line strictly before the last whose OBDD has at least
  `2^r − 2` internal nodes, `r > (ρ − 1/β) δ n / (6B)`.
* `CompileEvent c w`: every OBDD(∧, r) derivation that builds `⋀ F` has such a line with
  `r > c n`.
* **`random_kcnf_compile`**: for `k ≥ 3` and `α > 1/(k − 5/4)` there is `c > 0` with
  `CompileEvent c` with probability tending to `1`. No hypothesis is imported: above this
  density the formula is its own dense part (`denseEvent_whp`).
-/

open Finset Filter

namespace ObddLB

/-! ### Combining events that hold with high probability -/

section Whp

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]

theorem whp_and {E₁ E₂ : ∀ n, Ω n → Prop} [∀ n w, Decidable (E₁ n w)]
    [∀ n w, Decidable (E₂ n w)] [∀ n w, Decidable (E₁ n w ∧ E₂ n w)]
    (h₁ : Tendsto (fun n => Vendor.favg (fun w : Ω n => if E₁ n w then (0:ℝ) else 1))
      atTop (nhds 0))
    (h₂ : Tendsto (fun n => Vendor.favg (fun w : Ω n => if E₂ n w then (0:ℝ) else 1))
      atTop (nhds 0)) :
    Tendsto (fun n => Vendor.favg (fun w : Ω n => if E₁ n w ∧ E₂ n w then (0:ℝ) else 1))
      atTop (nhds 0) := by
  have hsum := h₁.add h₂
  simp only [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun n => Vendor.favg_nonneg fun w => by
    split_ifs <;> norm_num) (Eventually.of_forall fun n => ?_) hsum
  rw [← Vendor.favg_add]
  apply Vendor.favg_mono
  intro w
  by_cases a : E₁ n w <;> by_cases b : E₂ n w <;> simp [a, b]

theorem whp_mono {E₁ E : ∀ n, Ω n → Prop} [∀ n w, Decidable (E₁ n w)]
    [∀ n w, Decidable (E n w)] (N₀ : ℕ) (himp : ∀ n, N₀ ≤ n → ∀ w, E₁ n w → E n w)
    (h₁ : Tendsto (fun n => Vendor.favg (fun w : Ω n => if E₁ n w then (0:ℝ) else 1))
      atTop (nhds 0)) :
    Tendsto (fun n => Vendor.favg (fun w : Ω n => if E n w then (0:ℝ) else 1))
      atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => Vendor.favg_nonneg fun w => by
    split_ifs <;> norm_num) (eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩) h₁
  apply Vendor.favg_mono
  intro w
  by_cases a : E₁ n w
  · simp [a, himp n hn w a]
  · by_cases b : E n w <;> simp [a, b]

end Whp

/-- `0 < δ ≤ 1` for the expansion constant `δ = 1/(16 A⁴ β)`. -/
lemma expDelta_pos_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : 1 ≤ β) (k : ℕ) :
    0 < expDelta α β k ∧ expDelta α β k ≤ 1 := by
  have hA1 : 1 ≤ expA α β k := one_le_expA hα hβ k
  have hA4 : 1 ≤ expA α β k ^ 4 := one_le_pow₀ hA1
  have hβ0 : 0 < β := by linarith
  have hpos : 0 < 16 * expA α β k ^ 4 * β :=
    mul_pos (mul_pos (by norm_num) (pow_pos (by linarith) 4)) hβ0
  refine ⟨by rw [expDelta]; exact div_pos one_pos hpos, ?_⟩
  rw [expDelta, div_le_one hpos]
  nlinarith

/-! ### The event with a free expansion rate -/

/-- Expansion at `t0` with rate `β`, and a ball event with at most `ε₀ n` bad clauses. -/
def GenEvent (β : ℝ) (t0 B R : ℕ) (ε0 : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  (∀ T ⊆ formulaOf w, T.card ≤ t0 → β * (T.card : ℝ) ≤ ((varsOf T).card : ℝ)) ∧
  ∃ Bad : Finset (Clause (Fin n)),
    (∀ C ∈ formulaOf w, C ∉ Bad → (ball (formulaOf w) (2 * R) C).card ≤ B) ∧
    (Bad.card : ℝ) ≤ ε0 * n

/-- `BallEvent` is `GenEvent` at rate `β = k − 5/4`. -/
lemma BallEvent.gen {k t0 B R n m : ℕ} {ε0 : ℝ} {w : Fin m → Vendor.Clause n k}
    (h : BallEvent k t0 B R ε0 w) : GenEvent (betaK k) t0 B R ε0 w := h

/-- **Deterministic assembly.** -/
theorem GenEvent.compile {k t0 B R n m : ℕ} {β ρ δ : ℝ} {w : Fin m → Vendor.Clause n k}
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρβ : 1 / β < ρ) (hρ1 : ρ < 1) (hR1 : 1 ≤ R)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (hB : 1 ≤ B) (ht0 : δ * n - 1 ≤ t0) (hρt : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hn4 : 4 ≤ δ * n) (hnB : 6 * (B : ℝ) ≤ (ρ - 1 / β) * δ * n)
    (h : GenEvent β t0 B R ((ρ - 1 / β) * δ / 4) w)
    (P : ObddRDerivation (formulaOf w))
    (hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card) :
    ∃ (j : Fin (P.len + 1)) (r : ℕ), (ρ - 1 / β) * δ / (6 * B) * n < r ∧
      2 ^ r ≤ (P.line j).N + 2 ∧ j < Fin.last P.len := by
  obtain ⟨hexp, Bad, hball, hBad⟩ := h
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hβ0 : (0 : ℝ) < β := by linarith
  have hinv : (0 : ℝ) < 1 / β := by positivity
  have hρ0 : 0 ≤ ρ := by linarith
  set κ := ρ - 1 / β with hκ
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
  obtain ⟨j, r, hr, hN, -, -, hlt⟩ := P.wide_of_dense k (formulaOf_proper w)
    (formulaOf_vars_card w) β ρ t0 R hβ1 hβk hρ0 hρ1 hR1 hRβ hRρ hρt hρβ hexp Bad B hB hball
    hθ1 hlast
  exact ⟨j, r, lt_of_le_of_lt hθle hr, hN, hlt⟩

/-! ### Corollary `cor:compile`, second part -/

/-- Every OBDD(∧, r) derivation that builds `⋀ F` has a line strictly before the last whose
OBDD has at least `2^r − 2` internal nodes, for some `r > c n`. -/
def CompileEvent (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ P : ObddRDerivation (formulaOf w), P.Builds →
    ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (P.line j).N + 2 ∧
      j < Fin.last P.len

open Classical in
/-- **Corollary `cor:compile`, second part.** For `k ≥ 3` and `α > 1/(k − 5/4)`, with
probability tending to `1`, every OBDD(∧, r) derivation that builds `⋀ F`, for a random
`k`-CNF `F` with `⌊α n⌋` clauses, satisfiable or not, has an intermediate line whose OBDD has
at least `2^{cn} − 2` internal nodes. -/
theorem random_kcnf_compile (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 1 / betaK k < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if CompileEvent c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨p1, p2, -, p4, p5, p6, p7, p8⟩ := fixed_params hk
  have hβ0 : (0 : ℝ) < betaK k := by linarith
  have hinv : (0 : ℝ) < 1 / betaK k := by positivity
  have hα0 : 0 < α := lt_trans hinv hα
  obtain ⟨hδ0, hδ1⟩ := expDelta_pos_le_one hα0.le p1.le k
  -- ρ strictly between 1/β and min(4/5, α)
  obtain ⟨ρ, hρβ, hρr, hρα⟩ : ∃ ρ : ℝ, 1 / betaK k < ρ ∧ ρ < rhoK ∧ ρ < α := by
    have hmin : 1 / betaK k < min rhoK α := lt_min p8 hα
    exact ⟨(1 / betaK k + min rhoK α) / 2, by linarith,
      by linarith [min_le_left rhoK α], by linarith [min_le_right rhoK α]⟩
  have hρ1 : ρ < 1 := lt_trans hρr p4
  have hρ0 : 0 ≤ ρ := by linarith
  have hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ RK k := by
    rw [div_le_iff₀ (by linarith)]
    have h7 : (k : ℝ) * rhoK - 1 ≤ RK k * (1 - rhoK) := by
      rwa [div_le_iff₀ (by linarith)] at p7
    have hR0 : (0 : ℝ) ≤ RK k := Nat.cast_nonneg _
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith [mul_nonneg hk0 (sub_nonneg.2 hρr.le), mul_nonneg hR0 (sub_nonneg.2 hρr.le)]
  have hκ0 : 0 < ρ - 1 / betaK k := by linarith
  have hκ1 : ρ - 1 / betaK k ≤ 1 := by linarith
  have hε0 : 0 < (ρ - 1 / betaK k) * expDelta α (betaK k) k / 4 := by positivity
  have hε1 : (ρ - 1 / betaK k) * expDelta α (betaK k) k / 4 ≤ 1 := by nlinarith
  obtain ⟨B, hB, hT⟩ := ballEvent_whp k hk α hα0 (RK k) _ hε0 hε1
  have hD := denseEvent_whp k hk α ρ hρ0 hρα
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨(ρ - 1 / betaK k) * expDelta α (betaK k) k / (6 * B), by positivity, ?_⟩
  refine whp_mono (Ω := fun n : ℕ => Fin ⌊α * n⌋₊ → Vendor.Clause n k)
    ⌈((RK k : ℝ) + 4 + 6 * B / (ρ - 1 / betaK k)) / expDelta α (betaK k) k⌉₊ ?_ (whp_and hT hD)
  rintro n hn w ⟨hBall, W, hW, hWd⟩ P hP
  have hM : (RK k : ℝ) + 4 + 6 * B / (ρ - 1 / betaK k) ≤ expDelta α (betaK k) k * n := by
    have h1 := (Nat.le_ceil _).trans (by exact_mod_cast hn :
      ((⌈((RK k : ℝ) + 4 + 6 * B / (ρ - 1 / betaK k)) / expDelta α (betaK k) k⌉₊ : ℕ) : ℝ) ≤ n)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hR0 : (0 : ℝ) ≤ RK k := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ 6 * B / (ρ - 1 / betaK k) := by positivity
  have ht0 : expDelta α (betaK k) k * n - 1 ≤ (⌊expDelta α (betaK k) k * n⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (expDelta α (betaK k) k * n)
    linarith
  have hnB : 6 * (B : ℝ) ≤ (ρ - 1 / betaK k) * expDelta α (betaK k) k * n := by
    have h2 := mul_le_mul_of_nonneg_left hM hκ0.le
    have hκne : ρ - 1 / betaK k ≠ 0 := hκ0.ne'
    have h3 : (ρ - 1 / betaK k) * (6 * B / (ρ - 1 / betaK k)) = 6 * B := by
      rw [mul_comm, div_mul_cancel₀ _ hκne]
    nlinarith
  have hlast : ∃ W ⊆ P.label (Fin.last P.len), ρ * ((varsOf W).card : ℝ) < W.card := by
    rw [ObddRDerivation.Builds] at hP
    exact ⟨W, by rw [hP]; exact hW, hWd⟩
  exact hBall.gen.compile p1 p2 hρβ hρ1 p5 p6 hRρ hB ht0 (by linarith) (by linarith) hnB P hlast

end ObddLB
