/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Basic

/-!
# The arithmetic core of Lemma A

A minimal Hall violator gives:
- `X ≥ 1` non-unit elements;
- `g` touched gadgets;
- an original family of size `M = X + g` with at most `X + k g − 1` variables;
- if `g ≥ 2`, the Steiner bound `X ≥ R g`.

Expansion (when `M ≤ t0`) or hereditary density (always) then gives a
contradiction in every case.
-/

namespace ObddLB

theorem arith_core (X g k t0 R M : ℕ) (Vm β ρ : ℝ)
    (hβ1 : 1 < β) (hβk : (k : ℝ) < 2 * β) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hRβ : ((k : ℝ) - β) / (β - 1) ≤ R) (hRρ : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ R)
    (ht0 : ((k : ℝ) * ρ - 1) / (1 - ρ) ≤ t0)
    (hM : M = X + g) (hV : Vm ≤ (X : ℝ) + k * g - 1)
    (hexp : M ≤ t0 → β * (M : ℝ) ≤ Vm) (hdens : (M : ℝ) ≤ ρ * Vm)
    (hX : 1 ≤ X) (hst : 2 ≤ g → R * g ≤ X) : False := by
  have hb1 : (0 : ℝ) < β - 1 := by linarith
  have hr1 : (0 : ℝ) < 1 - ρ := by linarith
  have hRβ' : (k : ℝ) - β ≤ R * (β - 1) := (div_le_iff₀ hb1).mp hRβ
  have hRρ' : (k : ℝ) * ρ - 1 ≤ R * (1 - ρ) := (div_le_iff₀ hr1).mp hRρ
  have ht0' : (k : ℝ) * ρ - 1 ≤ t0 * (1 - ρ) := (div_le_iff₀ hr1).mp ht0
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX
  subst hM
  have hgr0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  push_cast at hexp hdens
  -- density chain: X + g ≤ ρ Vm ≤ ρ (X + k g - 1)
  have hρV : ρ * Vm ≤ ρ * ((X : ℝ) + k * g - 1) := mul_le_mul_of_nonneg_left hV hρ0
  rcases Nat.lt_or_ge g 2 with hg | hg
  · rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · -- g = 0
      simp only [Nat.cast_zero, mul_zero, add_zero] at hV hρV hdens hexp
      by_cases hs : X ≤ t0
      · have h := hexp (by simpa using hs)
        nlinarith [mul_nonneg hb1.le (by linarith : (0:ℝ) ≤ X)]
      · nlinarith [mul_pos hr1 (by linarith : (0:ℝ) < X)]
    · -- g = 1
      simp only [Nat.cast_one, mul_one] at hV hρV hdens hexp
      by_cases hs : X + 1 ≤ t0
      · have h := hexp hs
        nlinarith [mul_nonneg hb1.le (by linarith : (0:ℝ) ≤ (X : ℝ) - 1)]
      · have hXt : (t0 : ℝ) ≤ X := by
          have : t0 ≤ X := by omega
          exact_mod_cast this
        rcases eq_or_lt_of_le hρ0 with h0 | h0
        · subst h0; nlinarith
        · nlinarith [mul_nonneg hr1.le (by linarith : (0:ℝ) ≤ (X : ℝ) - t0)]
  · -- g ≥ 2: Steiner bound X ≥ R g
    have hRg : ((R : ℝ) * g) ≤ X := by exact_mod_cast hst hg
    have hgr : (2 : ℝ) ≤ g := by exact_mod_cast hg
    by_cases hs : X + g ≤ t0
    · have h := hexp hs
      nlinarith [mul_le_mul_of_nonneg_left hRg hb1.le,
        mul_le_mul_of_nonneg_right hRβ' hgr0]
    · rcases eq_or_lt_of_le hρ0 with h0 | h0
      · subst h0; nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hRg hr1.le,
          mul_le_mul_of_nonneg_right hRρ' hgr0]

end ObddLB
