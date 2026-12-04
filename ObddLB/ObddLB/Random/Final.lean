/-
Copyright (c) 2026 Stelios Anagnostopoulos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stelios Anagnostopoulos
-/
import ObddLB.Random.Main
import ObddLB.Random.ObddSize
import ObddLB.Reorder

/-!
# Final statements: OBDD sizes, one order and several orders

`random_kcnf_obdd_lb` (in `Main.lean`) is stated with `cutWidth`. Here the same event is
turned into statements about OBDD node counts (`OBDD.cutWidth_le`: `cutWidth ≤ N + 2`),
for refutations in one order (`Refutation`) and in several orders with reordering
(`RRefutation`, `theoremD_reorder`).

* `SizeEvent c w`: in every order, for every refutation and every choice of OBDDs computing
  its lines, some line has `N + 2 ≥ 2^r` with `r > c n`.
* `SizeEventR c w`: the same for OBDD(∧, r) refutations, each line's OBDD in its own order.
* `random_kcnf_obdd_size`, `random_kcnf_obddr_size`: both events hold with probability
  tending to `1`.
-/

open Filter Finset

namespace ObddLB

/-- Every OBDD(∧) refutation, in every order, has a line whose OBDD has at least `2^r - 2`
internal nodes, for some `r > c n`. -/
def SizeEvent (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ pos : Fin n → ℕ, Function.Injective pos → ∀ P : Refutation (formulaOf w),
    ∀ D : Fin (P.len + 1) → OBDD (Fin n) pos,
      (∀ j, (D j).Computes (fun z => CNFSat z (P.label j))) →
      ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (D j).N + 2

/-- Every OBDD(∧, r) refutation has a line whose OBDD, in that line's own order, has at
least `2^r - 2` internal nodes, for some `r > c n`. -/
def SizeEventR (c : ℝ) {n m k : ℕ} (w : Fin m → Vendor.Clause n k) : Prop :=
  ∀ P : RRefutation (formulaOf w),
    ∀ D : ∀ j : Fin (P.len + 1), OBDD (Fin n) (P.ord j),
      (∀ j, (D j).Computes (fun z => CNFSat z (P.label j))) →
      ∃ (j : Fin (P.len + 1)) (r : ℕ), c * n < r ∧ 2 ^ r ≤ (D j).N + 2

theorem HypEvent.size {k t0 B n m : ℕ} {c : ℝ} (hk : 3 ≤ k) {w : Fin m → Vendor.Clause n k}
    (h : HypEvent k t0 B c w) : SizeEvent c w := by
  intro pos hpos P D hD
  obtain ⟨j, k0, r, hr, hw⟩ := h.wide hk pos hpos P
  exact ⟨j, r, hr, hw.trans ((D j).cutWidth_le (hD j) k0)⟩

theorem HypEvent.sizeR {k t0 B n m : ℕ} {c : ℝ} (hk : 3 ≤ k) {w : Fin m → Vendor.Clause n k}
    (h : HypEvent k t0 B c w) : SizeEventR c w := by
  obtain ⟨ht0, hB, hexp, Bad, hball, hc, hθ⟩ := h
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := fixed_params hk
  intro P D hD
  obtain ⟨j, k0, r, hr, hw⟩ := theoremD_reorder (formulaOf w) k (formulaOf_proper w)
    (formulaOf_vars_card w) (betaK k) rhoK t0 (RK k) p1 p2 p3 p4 p5 p6 p7 ht0 p8 hexp Bad B hB
    hball hθ P
  exact ⟨j, r, lt_of_le_of_lt hc hr, hw.trans ((D j).cutWidth_le (hD j) k0)⟩

open Classical in
/-- A property implied by `HypEvent` fails with probability tending to `0`. -/
theorem whp_of_hyp (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α)
    (E : ℝ → ∀ {n : ℕ}, (Fin ⌊α * n⌋₊ → Vendor.Clause n k) → Prop)
    (hE : ∀ {t0 B n : ℕ} {c : ℝ} (w : Fin ⌊α * n⌋₊ → Vendor.Clause n k),
      HypEvent k t0 B c w → E c w) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if E c w then (0:ℝ) else 1)) atTop (nhds 0) := by
  obtain ⟨δ, -, B, -, c, hc, hT⟩ := hypEvent_whp k hk α hα
  refine ⟨c, hc, squeeze_zero' (Eventually.of_forall fun n =>
    Vendor.favg_nonneg fun w => by split_ifs <;> norm_num) (Eventually.of_forall fun n => ?_) hT⟩
  apply Vendor.favg_mono
  intro w
  by_cases hH : HypEvent k ⌊δ * n⌋₊ B c w
  · rw [ite_eq_left (hE w hH), ite_eq_left hH]
  · rw [ite_eq_right hH]; split_ifs <;> norm_num

open Classical in
/-- **Main theorem (sizes).** For `k ≥ 3` and `α > 0`, with probability tending to `1`, every
OBDD(∧) refutation of a random `k`-CNF with `⌊α n⌋` clauses, in every order, has a line
with at least `2^{cn} - 2` internal OBDD nodes. -/
theorem random_kcnf_obdd_size (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SizeEvent c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  whp_of_hyp k hk α hα (fun c _ w => SizeEvent c w) fun _w h => h.size hk

open Classical in
/-- **Main theorem for OBDD(∧, r) (sizes).** The same, for refutations with any number of
orders and reordering; each line's OBDD is in that line's own order. -/
theorem random_kcnf_obddr_size (k : ℕ) (hk : 3 ≤ k) (α : ℝ) (hα : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      Vendor.favg (fun w : Fin ⌊α * n⌋₊ → Vendor.Clause n k =>
        if SizeEventR c w then (0:ℝ) else 1)) atTop (nhds 0) :=
  whp_of_hyp k hk α hα (fun c _ w => SizeEventR c w) fun _w h => h.sizeR hk

end ObddLB
