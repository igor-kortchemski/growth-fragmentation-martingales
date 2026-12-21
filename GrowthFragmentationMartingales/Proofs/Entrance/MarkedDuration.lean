/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.PassageMoments
public import Mathlib.Probability.Distributions.Exponential

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N17

/-- A quadratic weight has finite integral against the unit exponential law. -/
theorem lintegral_expMeasure_quadratic_lt_top (B : ℝ) (hB : 0 ≤ B) :
    (∫⁻ r, ENNReal.ofReal ((r + B) * (1 + r)) ∂expMeasure 1) < ⊤ := by
  let M := max B 1
  have hM : 0 ≤ M := hB.trans (le_max_left _ _)
  have he (r : ℝ) (hr : 0 ≤ r) :
      (r + B) * (1 + r) ≤ (16 * M) * Real.exp ((1 / 2 : ℝ) * r) := by
    have hc : 1 + r ≤ 4 * Real.exp (r / 4) := by
      linarith [Real.add_one_le_exp (r / 4)]
    have hb : r + B ≤ M * (4 * Real.exp (r / 4)) := by
      calc
        r + B ≤ M * (1 + r) := by
          have hmr := mul_le_mul_of_nonneg_right (le_max_right B 1) hr
          linarith [le_max_left B 1]
        _ ≤ _ := mul_le_mul_of_nonneg_left hc hM
    calc
      _ ≤ (M * (4 * Real.exp (r / 4))) * (4 * Real.exp (r / 4)) :=
        mul_le_mul hb hc (by linarith) (by positivity)
      _ = _ := by
        rw [show (1 / 2 : ℝ) * r = r / 4 + r / 4 by ring, Real.exp_add]
        ring
  have hpdf (b : ℝ) : Measurable (exponentialPDF b) :=
    (measurable_exponentialPDFReal b).ennreal_ofReal
  change (∫⁻ r, ENNReal.ofReal ((r + B) * (1 + r))
    ∂volume.withDensity (exponentialPDF 1)) < ⊤
  rw [lintegral_withDensity_eq_lintegral_mul _ (hpdf 1) (by fun_prop)]
  calc
    _ ≤ ∫⁻ r, ENNReal.ofReal (32 * M) * exponentialPDF (1 / 2) r := by
      apply lintegral_mono
      intro r
      by_cases hr : 0 ≤ r
      · simp only [Pi.mul_apply, exponentialPDF_of_nonneg hr, one_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ Real.exp (-r) * ((16 * M) * Real.exp ((1 / 2 : ℝ) * r)) :=
            mul_le_mul_of_nonneg_left (he r hr) (Real.exp_nonneg _)
          _ = _ := by
            rw [show -(1 / 2 * r) = -r + (1 / 2 : ℝ) * r by ring, Real.exp_add]
            ring
      · simp [exponentialPDF_of_neg (lt_of_not_ge hr)]
    _ < ⊤ := by
      rw [lintegral_const_mul _ (hpdf _), lintegral_exponentialPDF_eq_one (by norm_num), mul_one]
      exact ENNReal.ofReal_lt_top

/-- Under a positive, finite unit-time mean, the passage duration has a finite first
moment even when weighted by one plus the independent exponential trigger. -/
theorem integrable_marked_duration {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c y ζ μ) (hi : Integrable (fun w => y w 1) μ)
    (hmean : 0 < ∫ w, y w 1 ∂μ) :
    Integrable (fun p : Ω × ℝ => (upperPassage p.2 (y p.1)).toReal * (1 + p.2))
      (μ.prod (expMeasure 1)) := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  obtain ⟨B, m, hB, hm, hbound⟩ := exists_lin_upperPassage_bound hy hi hmean
  let T (p : Ω × ℝ) := upperPassage p.2 (y p.1)
  have hT : Measurable T := measurable_upperPassage measurable_snd
    (fun s => (hy.measurable s).comp measurable_fst) fun p => hy.cadlag p.1
  have hr : ∀ᵐ r ∂expMeasure 1, 0 ≤ r := by
    have hzero : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with r hr'
    exact (lt_of_not_ge hr').le
  have hrp := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := expMeasure 1)).ae hr
  refine ⟨(hT.ennreal_toReal.mul (measurable_const.add measurable_snd)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (hrp.mono fun p hp => mul_nonneg ENNReal.toReal_nonneg
      (by linarith))).mpr ?_⟩
  have hmeas : Measurable (fun p : Ω × ℝ => T p * ENNReal.ofReal (1 + p.2)) :=
    hT.mul ((measurable_const.add measurable_snd).ennreal_ofReal)
  calc
    _ ≤ ∫⁻ p, T p * ENNReal.ofReal (1 + p.2) ∂μ.prod (expMeasure 1) := by
      apply lintegral_mono_ae
      filter_upwards [hrp] with p hp
      rw [ENNReal.ofReal_mul (by positivity)]
      gcongr
      exact ENNReal.ofReal_toReal_le
    _ = ∫⁻ r, (∫⁻ w, upperPassage r (y w) ∂μ) * ENNReal.ofReal (1 + r) ∂expMeasure 1 := by
      rw [lintegral_prod_symm _ hmeas.aemeasurable]
      congr 1
      funext r
      change (∫⁻ w, upperPassage r (y w) * ENNReal.ofReal (1 + r) ∂μ) = _
      exact lintegral_mul_const _ (measurable_upperPassage (a := fun _ => r)
        measurable_const hy.measurable hy.cadlag)
    _ ≤ ∫⁻ r, ENNReal.ofReal (1 / m) * ENNReal.ofReal ((r + B) * (1 + r)) ∂expMeasure 1 := by
      apply lintegral_mono_ae
      filter_upwards [hr] with r h
      calc
        _ ≤ ENNReal.ofReal ((r + B) / m) * ENNReal.ofReal (1 + r) := by
          gcongr
          exact hbound r h
        _ = _ := by
          rw [← ENNReal.ofReal_mul (div_nonneg (add_nonneg h hB) hm.le),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    _ < ⊤ := by
      rw [lintegral_const_mul _ (by fun_prop)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_expMeasure_quadratic_lt_top B hB)

end GrowthFragmentationMartingales.N17
