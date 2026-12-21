/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.T68.RankedCutoff
public import PlanarMapsGrowthFragmentations.Paths.LawMapping

public section

open Set Filter MeasureTheory PlanarMapsGrowthFragmentations
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.T68R

private theorem rankFamily_tail_zero {J : Type*} [Fintype J] {p : ℝ} (hp : 1 ≤ p)
    (x : J → ℝ) (hx : ∀ j, 0 ≤ x j) {i : ℕ} (hi : Fintype.card J ≤ i) :
    rankFamily p x i = 0 := by
  let r := rankFamily p x
  by_contra! h
  have hr : 0 < r i := lt_of_le_of_ne (r.2.2 i) (Ne.symm h)
  let a := r i / 2
  have hcounts := (T68.rankFamily_spec_and_sum hp x hx (Summable.of_finite)).1 a
    (half_pos hr)
  have hlo : ((i + 1 : ℕ) : ℕ∞) ≤ {k | a < r k}.encard := by
    rw [← Nat.encard_range]
    exact encard_mono fun k hk => (half_lt_self hr).trans_le (r.2.1 (Nat.le_of_lt_succ hk))
  have hhi : {j | a < x j}.encard ≤ (Fintype.card J : ℕ∞) := by
    simpa using (encard_mono (subset_univ {j | a < x j}))
  change {k | a < r k}.encard = _ at hcounts
  rw [hcounts] at hlo
  have hi' : (Fintype.card J : ℕ∞) ≤ (i : ℕ∞) := by exact_mod_cast hi
  have hbad := hlo.trans (hhi.trans hi')
  exact Nat.not_succ_le_self i (by exact_mod_cast hbad)

private theorem rankFamily_coord_sub_le {J : Type*} [Fintype J] {p : ℝ} (hp : 1 ≤ p)
    (x y : J → ℝ) (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    {d : ℝ} (hd : 0 ≤ d) (hxy : ∀ j, x j ≤ y j + d) (i : ℕ) :
    rankFamily p x i ≤ rankFamily p y i + d := by
  by_contra! h
  obtain ⟨a, ha, hai⟩ := exists_between h
  have hay : rankFamily p y i < a - d := by linarith
  have ha' := ((rankFamily p y).2.2 i).trans_lt hay
  have hax : 0 < a := by linarith
  have hlo : ((i + 1 : ℕ) : ℕ∞) ≤ {k | a < rankFamily p x k}.encard := by
    rw [← Nat.encard_range]
    exact encard_mono fun k hk =>
      hai.trans_le ((rankFamily p x).2.1 (Nat.le_of_lt_succ hk))
  have hhi : {k | a - d < rankFamily p y k}.encard ≤ (i : ℕ∞) := by
    rw [← Nat.encard_range i]
    apply encard_mono
    intro k hk
    change k < i
    exact lt_of_not_ge fun hki => (hk.trans_le ((rankFamily p y).2.1 hki)).not_gt hay
  rw [(T68.rankFamily_spec_and_sum hp x hx (Summable.of_finite)).1 a hax] at hlo
  rw [(T68.rankFamily_spec_and_sum hp y hy (Summable.of_finite)).1 (a - d) ha'] at hhi
  have hinc : {j | a < x j} ⊆ {j | a - d < y j} := by
    intro j hj
    exact sub_lt_iff_lt_add.mpr (hj.trans_le (hxy j))
  have hbad := hlo.trans ((encard_mono hinc).trans hhi)
  exact Nat.not_succ_le_self i (by exact_mod_cast hbad)

/-- Ranking the positive parts of a finite vector is continuous for the power metric. -/
theorem continuous_rankFamily_posPart {J : Type*} [Fintype J] {p : ℝ} (hp : 1 ≤ p) :
    Continuous (fun x : J → ℝ => rankFamily p fun j => max 0 (x j)) := by
  let N := Fintype.card J
  let r (x : J → ℝ) := rankFamily p fun j => max 0 (x j)
  let v (x : J → ℝ) (i : Fin N) := r x i
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    apply LipschitzWith.continuous (K := 1)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h (x y : J → ℝ) (j : J) : max 0 (x j) ≤ max 0 (y j) + dist x y := by
      have hj := dist_le_pi_dist x y j
      rw [Real.dist_eq, abs_le] at hj
      exact max_le (by positivity) (by linarith [le_max_right 0 (y j), hj.2])
    have hxy := rankFamily_coord_sub_le hp _ _ (fun j => le_max_left 0 (x j))
      (fun j => le_max_left 0 (y j)) dist_nonneg (h x y) i
    have hyx := rankFamily_coord_sub_le hp _ _ (fun j => le_max_left 0 (y j))
      (fun j => le_max_left 0 (x j)) dist_nonneg (h y x) i
    rw [dist_comm y x] at hyx
    change dist (r x i) (r y i) ≤ (1 : ℝ≥0) * dist x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    constructor <;> linarith
  let e : (Fin N → ℝ) → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p)) :=
    fun z => ∑ i : Fin N, lp.single (E := fun _ : ℕ => ℝ) _ (i : ℕ) (z i)
  have he : Continuous e := by
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) _ (i : ℕ)).continuous.comp
      (continuous_apply i)
  have hev (x : J → ℝ) : e (v x) = (r x).1 := by
    classical
    refine lp.ext (funext fun i => ?_)
    change (∑ j : Fin N, lp.single (E := fun _ : ℕ => ℝ) (ENNReal.ofReal (max 1 p)) (j : ℕ) (v x j)) i = r x i
    rw [lp.coeFn_sum, Finset.sum_apply]
    by_cases hi : i < N
    · let j : Fin N := ⟨i, hi⟩
      rw [Finset.sum_eq_single j]
      · exact lp.single_apply_self _ _ _
      · intro b _ hb
        exact lp.single_apply_ne _ _ _ (fun h => hb (Fin.ext h.symm))
      · simp
    · rw [rankFamily_tail_zero hp _ (fun _ => le_max_left _ _) (Nat.le_of_not_gt hi)]
      exact Finset.sum_eq_zero fun j _ =>
        lp.single_apply_ne _ _ _ (fun h => hi (h.symm ▸ j.isLt))
  apply continuous_induced_rng.2
  change Continuous fun x => (r x).1
  simpa only [Function.comp_def, hev] using he.comp hv

end GrowthFragmentationMartingales.T68R
