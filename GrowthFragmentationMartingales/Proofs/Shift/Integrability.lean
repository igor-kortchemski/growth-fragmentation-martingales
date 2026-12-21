/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Shift.Basic

/-! Integrability estimates for the shifted characteristics. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.N2Shift

lemma integrable_min_sq (c : Characteristics) :
    Integrable (fun y : ℝ => min 1 (y ^ 2)) c.levy := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  convert c.lintegral_min_sq_lt_top using 1
  apply lintegral_congr
  intro y
  rw [← ofReal_norm, Real.norm_of_nonneg (le_min zero_le_one (sq_nonneg y))]

lemma neg_exp_remainder_norm_le {t : ℝ} (ht : t ≤ 0) :
    ‖Real.exp t - 1 - t‖ ≤ t ^ 2 := by
  by_cases h : ‖t‖ ≤ 1
  · exact (Real.norm_exp_sub_one_sub_id_le h).trans (by simp [sq_abs])
  · have ht1 : t < -1 := by
      rw [Real.norm_eq_abs, abs_of_nonpos ht] at h
      linarith
    have hexp : 1 + t ≤ Real.exp t := by simpa [add_comm] using Real.add_one_le_exp t
    rw [Real.norm_of_nonneg (by linarith)]
    have ht0 : t < 0 := ht1.trans (by norm_num)
    have ht10 : t + 1 < 0 := by linarith
    have hprod : 0 < t * (t + 1) := mul_pos_of_neg_of_neg ht0 ht10
    have he1 : Real.exp t - 1 ≤ 0 := by
      have := Real.exp_le_one_iff.mpr ht
      linarith
    nlinarith

lemma smallIntegrand_eq_sub (q y : ℝ) :
    smallIntegrand q y =
      (Real.exp (q * y) - 1 - q * y) - q * (Real.exp y - 1 - y) := by
  unfold smallIntegrand
  ring

lemma smallIntegrand_norm_le_neg {q y : ℝ} (hq : 0 ≤ q) (hy : y ≤ 0) :
    ‖smallIntegrand q y‖ ≤ (q ^ 2 + q) * y ^ 2 := by
  have hqy : q * y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hq hy
  rw [smallIntegrand_eq_sub]
  calc
    ‖Real.exp (q * y) - 1 - q * y - q * (Real.exp y - 1 - y)‖
      ≤ ‖Real.exp (q * y) - 1 - q * y‖ + ‖q * (Real.exp y - 1 - y)‖ := norm_sub_le _ _
    _ ≤ (q * y) ^ 2 + q * y ^ 2 := by
      apply add_le_add (neg_exp_remainder_norm_le hqy)
      rw [norm_mul, Real.norm_of_nonneg hq]
      exact mul_le_mul_of_nonneg_left (neg_exp_remainder_norm_le hy) hq
    _ = (q ^ 2 + q) * y ^ 2 := by ring

/-- A quadratic bound near zero and a crude exponential bound away from zero. -/
noncomputable def smallBound (q : ℝ) : ℝ :=
  1 + q ^ 2 + q + (Real.exp q + 1 + q * (1 + Real.exp 1)) * (q + 1) ^ 2

lemma smallBound_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ smallBound q := by
  unfold smallBound
  positivity

lemma smallIntegrand_norm_le {q y : ℝ} (hq : 0 ≤ q) (hy : y ≤ 1) :
    ‖smallIntegrand q y‖ ≤ smallBound q * min 1 (y ^ 2) := by
  have hB : 0 ≤ Real.exp q + 1 + q * (1 + Real.exp 1) := by positivity
  have hAC : q ^ 2 + q ≤ smallBound q := by
    unfold smallBound
    nlinarith [mul_nonneg hB (sq_nonneg (q + 1))]
  have h1C : 1 + q ≤ smallBound q := by
    unfold smallBound
    nlinarith [mul_nonneg hB (sq_nonneg (q + 1)), sq_nonneg q]
  by_cases hy0 : y ≤ 0
  · by_cases hy1 : y ≤ -1
    · have hy2 : (1 : ℝ) ≤ y ^ 2 := by nlinarith
      rw [min_eq_left hy2]
      have habs : ‖smallIntegrand q y‖ ≤ 1 + q := by
        have he1 : Real.exp (q * y) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos hq hy0)
        have he2 : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy0
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> dsimp [smallIntegrand] <;>
          nlinarith [Real.exp_pos (q * y), Real.exp_pos y, sq_nonneg q]
      calc
        ‖smallIntegrand q y‖ ≤ 1 + q := habs
        _ ≤ smallBound q := h1C
        _ = smallBound q * 1 := (mul_one _).symm
    · have hy2 : y ^ 2 ≤ 1 := by nlinarith
      rw [min_eq_right hy2]
      exact (smallIntegrand_norm_le_neg hq hy0).trans
        (mul_le_mul_of_nonneg_right hAC (sq_nonneg y))
  · have hypos : 0 ≤ y := le_of_not_ge hy0
    have hy2 : y ^ 2 ≤ 1 := by nlinarith
    rw [min_eq_right hy2]
    let δ := (q + 1)⁻¹
    by_cases hyδ : y ≤ δ
    · have hδpos : 0 < δ := by dsimp [δ]; positivity
      have hqy : ‖q * y‖ ≤ 1 := by
        rw [norm_mul, Real.norm_of_nonneg hq, Real.norm_of_nonneg hypos]
        calc
          q * y ≤ q * δ := mul_le_mul_of_nonneg_left hyδ hq
          _ ≤ 1 := by
            have hqp : 0 < q + 1 := by linarith
            dsimp [δ]
            exact (mul_inv_le_iff₀ hqp).mpr (by nlinarith)
      have hnormy : ‖y‖ ≤ 1 := by
        rw [Real.norm_of_nonneg hypos]
        exact hy
      have h := calc
        ‖smallIntegrand q y‖
          ≤ ‖Real.exp (q * y) - 1 - q * y‖ + ‖q * (Real.exp y - 1 - y)‖ := by
            rw [smallIntegrand_eq_sub]; exact norm_sub_le _ _
        _ ≤ (q * y) ^ 2 + q * y ^ 2 := by
          apply add_le_add (by simpa only [Real.norm_eq_abs, sq_abs] using
            (Real.norm_exp_sub_one_sub_id_le hqy))
          rw [norm_mul, Real.norm_of_nonneg hq]
          exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs, sq_abs] using
            (Real.norm_exp_sub_one_sub_id_le hnormy)) hq
        _ = (q ^ 2 + q) * y ^ 2 := by ring
      exact h.trans (mul_le_mul_of_nonneg_right hAC (sq_nonneg y))
    · have hδy : δ < y := lt_of_not_ge hyδ
      have hy1 : 1 ≤ (q + 1) * y := by
        have h := mul_le_mul_of_nonneg_left hδy.le (show 0 ≤ q + 1 by linarith)
        have hmul : (q + 1) * δ = 1 := by dsimp [δ]; field_simp
        linarith
      have hnorm : ‖smallIntegrand q y‖ ≤ Real.exp q + 1 + q * (1 + Real.exp 1) := by
        calc
          ‖smallIntegrand q y‖ ≤ ‖Real.exp (q * y)‖ + ‖(1 : ℝ)‖ + ‖q * (1 - Real.exp y)‖ := by
            unfold smallIntegrand
            exact (norm_add_le _ _).trans
              (add_le_add (norm_sub_le (Real.exp (q * y)) (1 : ℝ)) le_rfl)
          _ ≤ Real.exp q + 1 + q * (1 + Real.exp 1) := by
            rw [norm_mul, Real.norm_of_nonneg hq, Real.norm_of_nonneg (Real.exp_pos _).le,
              norm_one]
            have hqy : q * y ≤ q := by nlinarith
            have hexpq : Real.exp (q * y) ≤ Real.exp q := Real.exp_le_exp.mpr hqy
            have hexpy : Real.exp y ≤ Real.exp 1 := Real.exp_le_exp.mpr hy
            have hrem : ‖1 - Real.exp y‖ ≤ 1 + Real.exp 1 := by
              calc
                ‖1 - Real.exp y‖ ≤ ‖(1 : ℝ)‖ + ‖Real.exp y‖ := norm_sub_le _ _
                _ ≤ 1 + Real.exp 1 := by
                  rw [norm_one, Real.norm_of_nonneg (Real.exp_pos _).le]
                  linarith
            nlinarith [mul_le_mul_of_nonneg_left hrem hq]
      calc
        ‖smallIntegrand q y‖ ≤ Real.exp q + 1 + q * (1 + Real.exp 1) := hnorm
        _ ≤ (Real.exp q + 1 + q * (1 + Real.exp 1)) * ((q + 1) * y) ^ 2 :=
          le_mul_of_one_le_right hB (by nlinarith [sq_nonneg ((q + 1) * y)])
        _ = (Real.exp q + 1 + q * (1 + Real.exp 1)) * (q + 1) ^ 2 * y ^ 2 := by ring
        _ ≤ smallBound q * y ^ 2 := by
          unfold smallBound
          nlinarith [mul_nonneg (by positivity : 0 ≤ q ^ 2 + q) (sq_nonneg y)]

lemma integrable_smallIntegrand (c : Characteristics) {q : ℝ} (hq : 0 ≤ q) :
    IntegrableOn (smallIntegrand q) (Iic 1) c.levy := by
  apply ((integrable_min_sq c).const_mul (smallBound q)).integrableOn.mono'
    (measurable_smallIntegrand q).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  simpa only [norm_mul, Real.norm_of_nonneg (smallBound_nonneg hq)] using
    smallIntegrand_norm_le hq hy

lemma integrable_weighted_smallIntegrand (c : Characteristics) {q ω : ℝ}
    (hq : 0 ≤ q) (hω : 0 ≤ ω) :
    IntegrableOn (fun y => Real.exp (ω * y) * smallIntegrand q y) (Iic 1) c.levy := by
  apply (((integrable_smallIntegrand c hq).norm).const_mul (Real.exp ω)).mono'
    ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
      (measurable_smallIntegrand q)).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  change y ≤ 1 at hy
  change ‖Real.exp (ω * y) * smallIntegrand q y‖ ≤ Real.exp ω * ‖smallIntegrand q y‖
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (ω * y) ≤ Real.exp ω := Real.exp_le_exp.mpr (by nlinarith)
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)



/-- The real negative power, integrable whenever its `ENNReal` moment is finite. -/
noncomputable def negativePower (q y : ℝ) : ℝ := (1 - Real.exp y) ^ q

lemma measurable_negativePower (q : ℝ) : Measurable (negativePower q) := by
  unfold negativePower
  fun_prop

lemma negativePower_nonneg {q y : ℝ} (hy : y ≤ 0) : 0 ≤ negativePower q y := by
  exact Real.rpow_nonneg (one_sub_exp_nonneg hy) q

lemma integrableOn_negativePower (c : Characteristics) {q : ℝ}
    (hq : negativeMoment c q ≠ ⊤) : IntegrableOn (negativePower q) (Iio 0) c.levy := by
  refine ⟨(measurable_negativePower q).aestronglyMeasurable.restrict, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have heq : (∫⁻ y in Iio 0, ‖negativePower q y‖ₑ ∂c.levy) = negativeMoment c q := by
    unfold negativeMoment
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    rw [← ofReal_norm, Real.norm_of_nonneg (negativePower_nonneg hy.le)]
    rfl
  rw [heq]
  exact lt_top_iff_ne_top.mpr hq

lemma ofReal_integral_negativePower (c : Characteristics) {q : ℝ}
    (hq : negativeMoment c q ≠ ⊤) :
    ENNReal.ofReal (∫ y in Iio 0, negativePower q y ∂c.levy) = negativeMoment c q := by
  apply ofReal_integral_eq_lintegral_ofReal (integrableOn_negativePower c hq)
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  exact negativePower_nonneg hy.le

lemma negativeMoment_coe_eq_integral (c : Characteristics) {q : ℝ}
    (hq : negativeMoment c q ≠ ⊤) :
    ((negativeMoment c q : ℝ≥0∞) : EReal) =
      ((∫ y in Iio 0, negativePower q y ∂c.levy : ℝ) : EReal) := by
  have hx : 0 ≤ ∫ y in Iio 0, negativePower q y ∂c.levy := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
    exact negativePower_nonneg hy.le
  rw [← ofReal_integral_negativePower c hq, EReal.coe_ennreal_ofReal, max_eq_left hx]

lemma integrableOn_compensationIntegrand (c : Characteristics) {ω : ℝ}
    (hω : negativeMoment c ω ≠ ⊤) :
    IntegrableOn (fun y => Real.exp y * negativePower ω y) (Iio 0) c.levy := by
  apply (integrableOn_negativePower c hω).mono'
    ((Real.measurable_exp.comp measurable_id).mul (measurable_negativePower ω)).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
  change ‖Real.exp y * negativePower ω y‖ ≤ negativePower ω y
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (negativePower_nonneg hy.le)]
  have he : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr hy.le
  calc
    Real.exp y * negativePower ω y ≤ 1 * negativePower ω y :=
      mul_le_mul_of_nonneg_right he (negativePower_nonneg (q := ω) hy.le)
    _ = negativePower ω y := one_mul _

lemma cutoffIntegrand_eq_one (ω y : ℝ) :
    (1 - Real.exp y) * (Real.exp (ω * y) - 1) =
      Real.exp (ω * y) * smallIntegrand 1 y - smallIntegrand (1 + ω) y +
        smallIntegrand ω y := by
  unfold smallIntegrand
  rw [show (1 + ω) * y = 1 * y + ω * y by ring, Real.exp_add]
  ring

end GrowthFragmentationMartingales.N2Shift
