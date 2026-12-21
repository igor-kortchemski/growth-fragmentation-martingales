/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage
public import GrowthFragmentationMartingales.Proofs.P22.Clock

public section

open MeasureTheory Set
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations (clock)

namespace GrowthFragmentationMartingales.N17

/-- The clock before passage is bounded by the passage duration times the integrand at
the threshold. The value at the endpoint can be above the threshold. -/
theorem clock_le_before_passage {β a : ℝ} {y : Path} {t : ℝ≥0}
    (hβ : 0 ≤ β) (ht : (t : ℝ≥0∞) ≤ upperPassage a y) :
    clock β y t ≤ ENNReal.ofReal (Real.exp (β * a)) * (t : ℝ≥0∞) := by
  rw [clock, ← restrict_Ioo_eq_restrict_Ioc]
  calc
    (∫⁻ s in Ioo 0 (t : ℝ), ENNReal.ofReal (Real.exp (β * y s.toNNReal))) ≤
        ∫⁻ _ in Ioo 0 (t : ℝ), ENNReal.ofReal (Real.exp (β * a)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hst : s.toNNReal < t := by
        exact NNReal.coe_lt_coe.mp (by simpa only [Real.coe_toNNReal _ hs.1.le] using hs.2)
      have hya := le_level_before_upperPassage ((ENNReal.coe_lt_coe.mpr hst).trans_le ht)
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hya hβ))
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- A cycle cut at level `L` contributes to the accumulated rescaled clock for a target
level `r` by at most its duration times the exponential discount of `max (r - L) 0`. -/
theorem rescaled_clock_le_before_two_passages {β L r : ℝ} {y : Path} {t : ℝ≥0}
    (hβ : 0 ≤ β) (hL : (t : ℝ≥0∞) ≤ upperPassage L y)
    (hr : (t : ℝ≥0∞) ≤ upperPassage r y) :
    ENNReal.ofReal (Real.exp (-(β * r))) * clock β y t ≤
      ENNReal.ofReal (Real.exp (-(β * max (r - L) 0))) * (t : ℝ≥0∞) := by
  have hmin : (t : ℝ≥0∞) ≤ upperPassage (min L r) y := by
    rcases le_total L r with hlr | hrl
    · simpa only [min_eq_left hlr] using hL
    · simpa only [min_eq_right hrl] using hr
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(β * r))) *
          (ENNReal.ofReal (Real.exp (β * min L r)) * (t : ℝ≥0∞)) := by
      gcongr
      exact clock_le_before_passage hβ hmin
    _ = _ := by
      have he : -(β * r) + β * min L r = -(β * max (r - L) 0) := by
        rcases le_total L r with hlr | hrl
        · rw [min_eq_left hlr, max_eq_left (sub_nonneg.mpr hlr)]
          ring
        · rw [min_eq_right hrl, max_eq_right (sub_nonpos.mpr hrl)]
          ring
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, he]

end GrowthFragmentationMartingales.N17
