/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Defs.Characteristics
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.KappaTheta

/-- The common density constant in `eq:PsiTheta`. -/
noncomputable def densityConstant (θ : ℝ) : ℝ := Real.Gamma (θ + 1) / Real.pi

/-- The multiplier of the density on the positive-jump side in `eq:PsiTheta`. -/
noncomputable def positiveMultiplier (θ : ℝ) : ℝ := Real.sin (Real.pi * (θ - 1 / 2))

/-- The law of the jump ratio in `eq:PsiTheta`, before taking logarithms. -/
noncomputable def ratioMeasure (θ : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioo (1 / 2) 1)).withDensity
      (fun x => ENNReal.ofReal (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1))) +
    ((volume : Measure ℝ).restrict (Ioi 1)).withDensity
      (fun x => ENNReal.ofReal
        (densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)))

/-- The Lévy measure in `eq:PsiTheta`. -/
noncomputable def levyMeasure (θ : ℝ) : Measure ℝ := (ratioMeasure θ).map Real.log

theorem densityConstant_pos {θ : ℝ} (hθ : -1 < θ) : 0 < densityConstant θ :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) Real.pi_pos

theorem positiveMultiplier_nonneg {θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    0 ≤ positiveMultiplier θ := by
  refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hθ.1)) ?_
  calc
    Real.pi * (θ - 1 / 2) ≤ Real.pi * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hθ.2]) Real.pi_pos.le
    _ = _ := mul_one _

private theorem ratioMeasure_null {θ : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hleft : Disjoint s (Ioo (1 / 2 : ℝ) 1)) (hright : Disjoint s (Ioi (1 : ℝ))) :
    ratioMeasure θ s = 0 := by
  rw [ratioMeasure, Measure.add_apply, withDensity_apply _ hs, withDensity_apply _ hs,
    Measure.restrict_restrict hs, Measure.restrict_restrict hs,
    hleft.inter_eq, hright.inter_eq]
  simp

theorem levyMeasure_zero (θ : ℝ) : levyMeasure θ {0} = 0 := by
  rw [levyMeasure, Measure.map_apply Real.measurable_log (measurableSet_singleton _)]
  refine ratioMeasure_null (Real.measurable_log (measurableSet_singleton _)) ?_ ?_
  · refine Set.disjoint_left.mpr fun x hx hxI => ?_
    have hlog : Real.log x = 0 := hx
    have := Real.exp_log (show 0 < x by linarith [hxI.1])
    rw [hlog, Real.exp_zero] at this
    exact hxI.2.ne this.symm
  · refine Set.disjoint_left.mpr fun x hx hxI => ?_
    have hlog : Real.log x = 0 := hx
    have := Real.exp_log (show 0 < x by linarith [show 1 < x from hxI])
    rw [hlog, Real.exp_zero] at this
    exact (show 1 < x from hxI).ne this

theorem levyMeasure_Iio_neg_log_two (θ : ℝ) : levyMeasure θ (Iio (-Real.log 2)) = 0 := by
  rw [levyMeasure, Measure.map_apply Real.measurable_log measurableSet_Iio]
  have hdisjoint : Disjoint (Real.log ⁻¹' Iio (-Real.log 2)) (Ioi (1 / 2 : ℝ)) := by
    refine Set.disjoint_left.mpr fun x hx hxI => ?_
    have hlog : Real.log x < -Real.log 2 := hx
    have hxpos : 0 < x := by linarith [show (1 / 2 : ℝ) < x from hxI]
    have h := Real.exp_lt_exp.mpr hlog
    rw [Real.exp_log hxpos, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    linarith [show (1 / 2 : ℝ) < x from hxI]
  refine ratioMeasure_null (Real.measurable_log measurableSet_Iio)
    (hdisjoint.mono_right fun _ hx => hx.1) (hdisjoint.mono_right ?_)
  intro x hx
  exact lt_trans (by norm_num) (show 1 < x from hx)

/-- The change from logarithmic jump sizes to jump ratios, for nonnegative integrands. -/
theorem lintegral_levyMeasure (θ : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂levyMeasure θ =
      (∫⁻ x in Ioo (1 / 2 : ℝ) 1,
        ENNReal.ofReal (densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1)) *
          f (Real.log x)) +
      (∫⁻ x in Ioi (1 : ℝ),
        ENNReal.ofReal
          (densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1)) *
          f (Real.log x)) := by
  have hcomp : Measurable (fun x => f (Real.log x)) := hf.comp Real.measurable_log
  rw [levyMeasure, lintegral_map hf Real.measurable_log, ratioMeasure, lintegral_add_measure,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcomp,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hcomp]
  simp only [Pi.mul_apply]

end GrowthFragmentationMartingales.KappaTheta
