/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StableContinuousDynkin
public import GrowthFragmentationMartingales.Proofs.P52.StablePowerCutoff
public import GrowthFragmentationMartingales.Proofs.P52.StableMoment

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace GrowthFragmentationMartingales.P52

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → Path} {θ ρ C : ℝ}

private theorem killedPower_add_one_le {q : ℝ} (hq : 0 < q) (y : ℝ) :
    killedPower q (1 + y) ≤ (2 : ℝ) ^ q * (1 + |y| ^ q) := by
  have hh : max 0 (1 + y) ≤ 2 * max 1 |y| := by
    refine max_le (by have := le_max_left 1 |y|; linarith) ?_
    linarith [le_max_left 1 |y|, le_max_right 1 |y|, le_abs_self y]
  refine (Real.rpow_le_rpow (le_max_left _ _) hh hq.le).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
  rcases le_total |y| 1 with hy | hy
  · rw [max_eq_left hy, Real.one_rpow]
    linarith [Real.rpow_nonneg (abs_nonneg y) q]
  · rw [max_eq_right hy]
    linarith

theorem measurable_killedPower (q : ℝ) : Measurable (killedPower q) :=
  (measurable_const.max measurable_id).pow_const _

/-- At every finite time the positive power of the unit-start stable process is integrable. -/
theorem integrable_stable_killedPower (hX : IsStableProcess θ ρ C X μ) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (hqθ : q < θ) (T : ℝ≥0) :
    Integrable (fun w => killedPower q (1 + X w T)) μ := by
  let := hX.isProbabilityMeasure
  obtain ⟨B, hB, h⟩ := stable_abs_moment_uniform hX hC hq hqθ T
  have hm : AEStronglyMeasurable (fun w => killedPower q (1 + X w T)) μ :=
    ((measurable_killedPower q).comp ((hX.measurable T).const_add 1)).aestronglyMeasurable
  have ha : Integrable (fun w => |X w T| ^ q) μ :=
    ⟨((continuous_abs.measurable.comp (hX.measurable T)).pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg (X w T)) _)).mpr
        ((h T le_rfl).trans_lt hB)⟩
  refine (((integrable_const 1).add ha).const_mul ((2 : ℝ) ^ q)).mono' hm (ae_of_all _ fun w => ?_)
  unfold killedPower
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
  exact killedPower_add_one_le hq (X w T)

/-- Positive stable power moments are jointly integrable over probability and a finite time
interval, which controls polynomial growth of the localized generator. -/
theorem integrable_stable_killedPower_time (hX : IsStableProcess θ ρ C X μ) (hC : 0 < C)
    {q : ℝ} (hq : 0 < q) (hqθ : q < θ) (T : ℝ≥0) :
    Integrable (fun p : ℝ × Ω => killedPower q (1 + X p.2 p.1.toNNReal))
      ((volume.restrict (Ioc (0 : ℝ) (T : ℝ))).prod μ) := by
  let := hX.isProbabilityMeasure
  obtain ⟨B, hB, h⟩ := stable_abs_moment_uniform hX hC hq hqθ T
  let V := volume.restrict (Ioc (0 : ℝ) (T : ℝ))
  have hm : Measurable (fun p : ℝ × Ω => X p.2 p.1.toNNReal) := by
    simpa only [Function.comp_def, zero_add] using (measurable_stableValue_joint hX 0).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  let Y (p : ℝ × Ω) := |X p.2 p.1.toNNReal| ^ q
  have hY : Measurable Y := (continuous_abs.measurable.comp hm).pow_const _
  have hYnonneg (p : ℝ × Ω) : 0 ≤ Y p := Real.rpow_nonneg (abs_nonneg _) _
  have hYa : Integrable Y (V.prod μ) := by
    refine ⟨hY.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hYnonneg)).mpr ?_⟩
    rw [lintegral_prod _ hY.ennreal_ofReal.aemeasurable]
    refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun t ht => ?_)
      (lintegral_const_lt_top hB.ne)
    exact h t.toNNReal (by simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2)
  refine (((integrable_const 1).add hYa).const_mul ((2 : ℝ) ^ q)).mono'
    ((measurable_killedPower q).comp (hm.const_add 1)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  unfold killedPower
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left _ _) _)]
  exact killedPower_add_one_le hq _

end GrowthFragmentationMartingales.P52
