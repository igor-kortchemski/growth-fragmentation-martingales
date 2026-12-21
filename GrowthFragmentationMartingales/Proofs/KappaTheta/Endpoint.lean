/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Beta
public import GrowthFragmentationMartingales.Statements.Section6
public import PlanarMapsGrowthFragmentations.Limit.ExponentsGammaNu

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.KappaTheta

private theorem ratioMeasure_three_halves :
    ratioMeasure (3 / 2) = ENNReal.ofReal (densityConstant (3 / 2)) •
      PlanarMapsGrowthFragmentations.nu := by
  have hs : positiveMultiplier (3 / 2) = 0 := by
    unfold positiveMultiplier
    rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, mul_one, Real.sin_pi]
  unfold ratioMeasure PlanarMapsGrowthFragmentations.nu
  simp only [hs, mul_zero, zero_mul, ENNReal.ofReal_zero]
  rw [show (fun _ : ℝ => (0 : ℝ≥0∞)) = 0 from rfl, withDensity_zero, add_zero]
  rw [← withDensity_smul _ PlanarMapsGrowthFragmentations.K2.nuDensity_measurable,
    ← restrict_Ioo_eq_restrict_Ico]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx₀ : 0 ≤ x := by linarith [hx.1]
  have hx₁ : 0 ≤ 1 - x := sub_nonneg.mpr hx.2.le
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul
    (densityConstant_pos (by norm_num : (-1 : ℝ) < 3 / 2)).le, Real.mul_rpow hx₀ hx₁]
  congr 1
  norm_num
  ring

theorem ae_levyMeasure_three_halves_negative :
    ∀ᵐ y ∂levyMeasure (3 / 2), y ∈ Iio (0 : ℝ) := by
  unfold levyMeasure
  apply (ae_map_iff Real.measurable_log.aemeasurable (measurableSet_Iio (a := (0 : ℝ)))).mpr
  rw [ratioMeasure_three_halves]
  apply Measure.ae_smul_measure _ _
  filter_upwards [PlanarMapsGrowthFragmentations.K2.ae_nu_mem] with x hx
  exact Real.log_neg (by linarith [hx.1]) hx.2

theorem integral_levyMeasure_three_halves (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ y, f y ∂levyMeasure (3 / 2) =
      densityConstant (3 / 2) * ∫ x, f (Real.log x) ∂PlanarMapsGrowthFragmentations.nu := by
  rw [levyMeasure, integral_map Real.measurable_log.aemeasurable hf.aestronglyMeasurable,
    ratioMeasure_three_halves, integral_smul_measure,
    ENNReal.toReal_ofReal (densityConstant_pos (by norm_num : (-1 : ℝ) < 3 / 2)).le, smul_eq_mul]

theorem cutoffCumulant_three_halves {q : ℝ} (hq : 3 / 2 < q) :
    cutoffCumulant (3 / 2) q = densityConstant (3 / 2) *
      ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂PlanarMapsGrowthFragmentations.nu := by
  have hn := ae_levyMeasure_three_halves_negative
  have hs : (levyMeasure (3 / 2)).restrict (Iic 1) = levyMeasure (3 / 2) :=
    Measure.restrict_eq_self_of_ae_mem (hn.mono fun _ hy => hy.le.trans zero_le_one)
  have hl : (levyMeasure (3 / 2)).restrict (Ioi 1) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    have hev : ∀ᵐ y ∂levyMeasure (3 / 2), y ∉ Ioi (1 : ℝ) :=
      hn.mono fun _ hy hy' => (hy.le.trans zero_le_one).not_gt hy'
    simpa only [ae_iff, not_not, ofPred_mem_eq] using hev
  have ht := Measure.restrict_eq_self_of_ae_mem hn
  have hp :
      (∫ x, (Real.exp (q * Real.log x) - 1 + q * (1 - Real.exp (Real.log x)))
        ∂PlanarMapsGrowthFragmentations.nu) =
      ∫ x, (x ^ q - 1 + q * (1 - x)) ∂PlanarMapsGrowthFragmentations.nu := by
    apply integral_congr_ae
    filter_upwards [PlanarMapsGrowthFragmentations.K2.ae_nu_mem] with x hx
    have hx₀ : 0 < x := by linarith [hx.1]
    simp only [Real.exp_log hx₀, Real.rpow_def_of_pos hx₀, mul_comm q (Real.log x)]
  have hd :
      (∫ x, (1 - Real.exp (Real.log x)) ^ q ∂PlanarMapsGrowthFragmentations.nu) =
      ∫ x, (1 - x) ^ q ∂PlanarMapsGrowthFragmentations.nu := by
    apply integral_congr_ae
    filter_upwards [PlanarMapsGrowthFragmentations.K2.ae_nu_mem] with x hx
    rw [Real.exp_log (by linarith [hx.1])]
  unfold cutoffCumulant
  rw [hs, hl, ht, integral_zero_measure, add_zero,
    integral_levyMeasure_three_halves _ (by fun_prop),
    integral_levyMeasure_three_halves _ (by fun_prop), hp, hd, ← mul_add,
    ← integral_add (PlanarMapsGrowthFragmentations.K2.integrable_psiRemainder hq)
      (PlanarMapsGrowthFragmentations.K2.integrable_tail hq)]

private theorem inv_gamma_eq_reflection {z : ℝ} (hz : z < 1) :
    (Real.Gamma z)⁻¹ = Real.sin (Real.pi * z) * Real.Gamma (1 - z) / Real.pi := by
  have hg := (Real.Gamma_pos_of_pos (sub_pos.mpr hz)).ne'
  have h := Real.Gamma_mul_Gamma_one_sub z
  have h' : Real.Gamma z = (Real.pi / Real.sin (Real.pi * z)) / Real.Gamma (1 - z) :=
    (eq_div_iff hg).mpr h
  rw [h', inv_div, div_div_eq_mul_div, mul_comm (Real.Gamma (1 - z))]

private theorem densityConstant_three_halves_mul :
    densityConstant (3 / 2) * (4 * √Real.pi / 3) = 1 := by
  rw [densityConstant, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Real.Gamma_one_half_eq]
  have hs := Real.sq_sqrt Real.pi_pos.le
  field_simp [Real.pi_ne_zero]
  nlinarith

/-- At `θ = 3/2` the locally largest characteristics realize the cumulant on its domain. -/
theorem isKappaThetaCell_three_halves :
    IsKappaThetaCell (3 / 2) (characteristics (3 / 2) (by constructor <;> norm_num)
      (-(8 / 3) * densityConstant (3 / 2))) := by
  refine ⟨rfl, levyMeasure_Iio_neg_log_two _, ?_⟩
  intro q hq
  have hq₀ := hq.1
  have hq₄ : q < 4 := by linarith [hq.2]
  rw [characteristics_kappa_eq_coe _ hq, cutoffCumulant_three_halves hq₀, EReal.coe_eq_coe_iff]
  have hint := PlanarMapsGrowthFragmentations.K2.integral_kappaIntegrand_eq hq₀
  rw [PlanarMapsGrowthFragmentations.K2.integral_kappaSym_eq_gamma hq₀] at hint
  calc
    _ = densityConstant (3 / 2) * (-(8 / 3) * q +
          ∫ x, (x ^ q - 1 + q * (1 - x) + (1 - x) ^ q) ∂PlanarMapsGrowthFragmentations.nu) := by
      ring
    _ = Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3) := by
      rw [hint]
      calc
        _ = (densityConstant (3 / 2) * (4 * √Real.pi / 3)) *
            (Real.Gamma (q - 3 / 2) / Real.Gamma (q - 3)) := by ring
        _ = _ := by rw [densityConstant_three_halves_mul, one_mul]
    _ = _ := by
      rw [div_eq_mul_inv, inv_gamma_eq_reflection (show q - 3 < 1 by linarith), kappaTheta]
      have hangle : Real.pi * (q - 3) = Real.pi * (q - 3 / 2) + Real.pi / 2 -
          (2 * Real.pi) := by ring
      rw [hangle, Real.sin_sub_two_pi, Real.sin_add_pi_div_two,
        show (1 : ℝ) + 2 * (3 / 2) - q = 1 - (q - 3) by ring]
      ring

end GrowthFragmentationMartingales.KappaTheta
