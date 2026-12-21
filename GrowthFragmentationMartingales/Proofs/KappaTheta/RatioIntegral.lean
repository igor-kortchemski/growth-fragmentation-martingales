/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.BranchSum
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.KappaTheta

private theorem density_integral {s : Set ℝ} (hs : MeasurableSet s) {d f : ℝ → ℝ}
    (hd : Measurable d) (hn : ∀ x ∈ s, 0 ≤ d x)
    (hi : IntegrableOn (fun x => d x * f x) s) :
    Integrable f ((volume.restrict s).withDensity fun x => ENNReal.ofReal (d x)) ∧
      (∫ x, f x ∂(volume.restrict s).withDensity (fun x => ENNReal.ofReal (d x))) =
        ∫ x in s, d x * f x := by
  have hm := ENNReal.measurable_ofReal.comp hd
  have hfinite : ∀ᵐ x ∂volume.restrict s, ENNReal.ofReal (d x) < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have heq : (fun x => d x * f x) =ᵐ[volume.restrict s]
      fun x => (ENNReal.ofReal (d x)).toReal • f x := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [ENNReal.toReal_ofReal (hn x hx), smul_eq_mul]
  exact ⟨(integrable_withDensity_iff_integrable_smul' hm hfinite).mpr (hi.congr heq),
    (integral_withDensity_eq_integral_toReal_smul hm hfinite f).trans (integral_congr_ae heq.symm)⟩

/-- The compensations used for the two real Beta integrals, written in logarithmic coordinates. -/
noncomputable def combinedKernel (q y : ℝ) : ℝ :=
  Real.exp (q * y) - 1 + q * (1 - Real.exp y) +
    (Iio (0 : ℝ)).indicator (fun z => (1 - Real.exp z) ^ q - q * (1 - Real.exp z) ^ 2) y

private theorem combinedKernel_neg_weight {θ q x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1) *
        combinedKernel q (Real.log x) = densityConstant θ * symmetricNegative (-θ) q x := by
  have hx₀ : 0 < x := by linarith [hx.1]
  have hxq : Real.exp (q * Real.log x) = x ^ q := by
    rw [Real.rpow_def_of_pos hx₀, mul_comm]
  rw [combinedKernel, indicator_of_mem (show Real.log x ∈ Iio (0 : ℝ) from Real.log_neg hx₀ hx.2),
    Real.exp_log hx₀, hxq]
  unfold symmetricNegative negComp negDaughter
  ring

private theorem combinedKernel_pos_weight {θ q x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) :
    densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1) *
        combinedKernel q (Real.log x) = densityConstant θ * positiveMultiplier θ *
      positiveKernel θ q x := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hxq : Real.exp (q * Real.log x) = x ^ q := by
    rw [Real.rpow_def_of_pos hx₀, mul_comm]
  rw [combinedKernel, indicator_of_notMem
    (show Real.log x ∉ Iio (0 : ℝ) from not_lt.mpr (Real.log_nonneg hx.le)),
    add_zero, Real.exp_log hx₀, hxq, positiveKernel]
  ring

theorem combinedKernel_integrable_integral {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : q ∈ Ioo θ (2 * θ + 1)) :
    Integrable (combinedKernel q) (levyMeasure θ) ∧
      (∫ y, combinedKernel q y ∂levyMeasure θ) =
        densityConstant θ * ((∫ x in Ioo (1 / 2 : ℝ) 1, symmetricNegative (-θ) q x) +
          positiveMultiplier θ * ∫ x in Ioi (1 : ℝ), positiveKernel θ q x) := by
  have hd := (densityConstant_pos (by linarith [hθ.1] : -1 < θ)).le
  have hS := positiveMultiplier_nonneg hθ
  have hm : Measurable (combinedKernel q) := by
    have hcomp : Measurable (fun y => Real.exp (q * y) - 1 + q * (1 - Real.exp y)) := by fun_prop
    have hdau : Measurable (fun y => (1 - Real.exp y) ^ q - q * (1 - Real.exp y) ^ 2) := by
      fun_prop
    exact hcomp.add (hdau.indicator measurableSet_Iio)
  have hL : IntegrableOn (fun x => symmetricNegative (-θ) q x) (Ioo (1 / 2) 1) :=
    (integrableOn_symmetricNegative (b := -θ) (q := q)
      (by linarith [hθ.2]) (by linarith [hq.1])).mono_set
      (Ioo_subset_Ioo_left (by norm_num))
  have hR := integrableOn_positiveKernel (by linarith [hθ.1]) (by linarith [hθ.2]) hq.2
  obtain ⟨hiL, heL⟩ := density_integral measurableSet_Ioo
    (d := fun x => densityConstant θ * x ^ (-θ - 1) * (1 - x) ^ (-θ - 1))
    (f := fun x => combinedKernel q (Real.log x)) (by fun_prop)
    (fun x hx => mul_nonneg (mul_nonneg hd (Real.rpow_nonneg (by linarith [hx.1]) _))
      (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
    (IntegrableOn.congr_fun (hL.const_mul (densityConstant θ))
      (fun _ hx => (combinedKernel_neg_weight hx).symm) measurableSet_Ioo)
  obtain ⟨hiR, heR⟩ := density_integral measurableSet_Ioi
    (d := fun x => densityConstant θ * positiveMultiplier θ * x ^ (-θ - 1) * (x - 1) ^ (-θ - 1))
    (f := fun x => combinedKernel q (Real.log x)) (by fun_prop)
    (fun x hx => mul_nonneg (mul_nonneg (mul_nonneg hd hS) (Real.rpow_nonneg
      (zero_le_one.trans (show 1 ≤ x from hx.le)) _)) (Real.rpow_nonneg (sub_nonneg.mpr hx.le) _))
    (IntegrableOn.congr_fun (hR.const_mul (densityConstant θ * positiveMultiplier θ))
      (fun _ hx => (combinedKernel_pos_weight hx).symm) measurableSet_Ioi)
  constructor
  · rw [levyMeasure, integrable_map_measure hm.aestronglyMeasurable Real.measurable_log.aemeasurable,
      ratioMeasure, integrable_add_measure]
    exact ⟨hiL, hiR⟩
  · rw [levyMeasure, integral_map Real.measurable_log.aemeasurable hm.aestronglyMeasurable,
      ratioMeasure, integral_add_measure hiL hiR, heL, heR]
    have h1 := setIntegral_congr_fun (μ := volume) measurableSet_Ioo
      (fun _ hx => combinedKernel_neg_weight (θ := θ) (q := q) hx)
    have h2 := setIntegral_congr_fun (μ := volume) measurableSet_Ioi
      (fun _ hx => combinedKernel_pos_weight (θ := θ) (q := q) hx)
    change (∫ x in Ioo (1 / 2 : ℝ) 1, _ * combinedKernel q (Real.log x)) +
      (∫ x in Ioi (1 : ℝ), _ * combinedKernel q (Real.log x)) = _
    rw [h1, h2, integral_const_mul, integral_const_mul]
    ring

end GrowthFragmentationMartingales.KappaTheta
