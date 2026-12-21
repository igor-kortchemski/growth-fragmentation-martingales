/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.P52.StablePowerIndexOne

public section

open MeasureTheory Set

namespace GrowthFragmentationMartingales.P52

private noncomputable def cutoffDifference (u t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then -u / (1 - t) else u / t

private theorem integrableOn_cutoffDifference (u : ℝ) :
    IntegrableOn (cutoffDifference u) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (cutoffDifference u) := by
    unfold cutoffDifference
    exact Measurable.ite (measurableSet_le measurable_id measurable_const)
      (by fun_prop) (by fun_prop)
  refine (integrable_const (2 * |u|)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
  simp only [cutoffDifference, Real.norm_eq_abs]
  split_ifs with h
  · rw [abs_div, abs_neg, abs_of_pos (sub_pos.mpr ht.2)]
    apply (div_le_iff₀ (sub_pos.mpr ht.2)).mpr
    nlinarith [abs_nonneg u]
  · rw [abs_div, abs_of_pos ht.1]
    apply (div_le_iff₀ ht.1).mpr
    nlinarith [abs_nonneg u]

private theorem integral_cutoffDifference (u : ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, cutoffDifference u t = 0 := by
  have he := intervalIntegral.integral_comp_sub_left (cutoffDifference u) (a := 0) (b := 1) 1
  simp only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo] at he
  have hnull : volume.restrict (Ioo (0 : ℝ) 1) {(1 / 2 : ℝ)} = 0 := by
    exact le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) bot_le
  have hr : (fun t => cutoffDifference u (1 - t)) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      (fun t => -cutoffDifference u t) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with t ht
    have ht' : t ≠ 1 / 2 := ht
    rcases ht'.lt_or_gt with hl | hh
    · dsimp only [cutoffDifference]
      rw [ite_eq_right (show ¬1 - t ≤ (1 : ℝ) / 2 by linarith), ite_eq_left hl.le, neg_div, neg_neg]
    · dsimp only [cutoffDifference]
      rw [ite_eq_left (show 1 - t ≤ (1 : ℝ) / 2 by linarith), ite_eq_right hh.not_ge,
        sub_sub_cancel, neg_div]
  rw [integral_congr_ae hr, integral_neg] at he
  linarith

private theorem integrableOn_stablePositiveBeta_at_one {u : ℝ} (hu : u < 1) :
    IntegrableOn (stablePositiveBeta 1 u) (Ioo (0 : ℝ) 1) :=
  integrable_stablePositiveBeta_bound zero_lt_one hu (b := -1) (by norm_num)

/-- At index one the unit cutoff and the bounded positive-jump compensator
give identical power integrals. -/
theorem integral_stable_power_positive_at_one {u : ℝ} (hu : u < 1) :
    (∫ x in Ioi (1 : ℝ), (x ^ u - 1 - (if x ≤ 2 then u * (x - 1) else 0)) * (x - 1) ^ (-2 : ℝ)) =
      ∫ t in Ioo (0 : ℝ) 1, stablePositiveBeta 1 u t := by
  let G (t : ℝ) := t ^ (-2 : ℝ) *
    ((1 - t) ^ (-u) - 1 - (if 1 / (1 - t) ≤ 2 then u * ((1 - t)⁻¹ - 1) else 0))
  rw [KappaTheta.integral_Ioi_one_inv]
  calc
    _ = ∫ t in Ioo (0 : ℝ) 1, G (1 - t) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only [G]
      rw [sub_sub_cancel, one_div, Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le]
      have hweight : t⁻¹ ^ 2 * (t⁻¹ - 1) ^ (-2 : ℝ) = (1 - t) ^ (-2 : ℝ) := by
        rw [show t⁻¹ - 1 = (1 - t) / t by field_simp [ht.1.ne'],
          Real.div_rpow (sub_nonneg.mpr ht.2.le) ht.1.le,
          ← Real.rpow_two (t⁻¹), Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le,
          mul_comm, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht.1 _).ne']
      rw [← hweight]
      ring
    _ = ∫ t in Ioo (0 : ℝ) 1, G t := by
      have he := intervalIntegral.integral_comp_sub_left G (a := 0) (b := 1) 1
      simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo] using he
    _ = _ := by
      have he (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
          G t = stablePositiveBeta 1 u t + cutoffDifference u t := by
        have htz : t ≠ 0 := ht.1.ne'
        have ht' : 0 < 1 - t := sub_pos.mpr ht.2
        have hi : 1 / (1 - t) ≤ 2 ↔ t ≤ 1 / 2 := by
          rw [div_le_iff₀ ht']
          constructor <;> intro hh <;> linarith
        dsimp only [G, stablePositiveBeta, cutoffDifference]
        by_cases h : t ≤ 1 / 2
        · rw [ite_eq_left (hi.mpr h), ite_eq_left h]
          norm_num only [sub_self, Real.rpow_zero, mul_one, show (-1 : ℝ) - 1 = -2 by norm_num,
            Real.rpow_neg ht.1.le, Real.rpow_two]
          field_simp [htz, ht'.ne']
          ring
        · rw [ite_eq_right (mt hi.mp h), ite_eq_right h]
          norm_num only [sub_self, Real.rpow_zero, mul_one, show (-1 : ℝ) - 1 = -2 by norm_num,
            Real.rpow_neg ht.1.le, Real.rpow_two]
          field_simp [htz, ht'.ne']
          ring
      rw [setIntegral_congr_fun measurableSet_Ioo he, integral_add
        (integrableOn_stablePositiveBeta_at_one hu) (integrableOn_cutoffDifference u),
        integral_cutoffDifference, add_zero]

end GrowthFragmentationMartingales.P52
