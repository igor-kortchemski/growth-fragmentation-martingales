/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.KappaTheta.Moments

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace GrowthFragmentationMartingales.KappaTheta

private theorem log_sq_le_left {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.log x ^ 2 ≤ 4 * (1 - x) ^ 2 := by
  have hxpos : 0 < x := by linarith [hx.1]
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hxpos.le hx.2.le
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
  rw [Real.log_inv] at hinv
  have hdiv : x⁻¹ - 1 = (1 - x) / x := by field_simp
  have hbound : (1 - x) / x ≤ 2 * (1 - x) := by
    apply (div_le_iff₀ hxpos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2.le) (show 0 ≤ 2 * x - 1 by linarith [hx.1])]
  have hneg := hinv.trans (hdiv ▸ hbound)
  calc
    Real.log x ^ 2 = (-Real.log x) ^ 2 := by ring
    _ ≤ (2 * (1 - x)) ^ 2 := by gcongr; exact neg_nonneg.mpr hlog
    _ = _ := by ring

private theorem log_sq_le_right {x : ℝ} (hx : 1 < x) :
    Real.log x ^ 2 ≤ (x - 1) ^ 2 := by
  have hlog₀ := Real.log_nonneg hx.le
  have hlog := Real.log_le_sub_one_of_pos (zero_lt_one.trans hx)
  gcongr

private theorem lintegral_Ioi_split (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (1 : ℝ), f x =
      (∫⁻ x in Ioo (1 : ℝ) 2, f x) + (∫⁻ x in Ici (2 : ℝ), f x) := by
  rw [← Ioo_union_Ici_eq_Ioi (by norm_num : (1 : ℝ) < 2), lintegral_union measurableSet_Ici]
  exact Set.disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy

theorem lintegral_min_sq_levyMeasure_lt_top {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) :
    ∫⁻ y, ENNReal.ofReal (min 1 (y ^ 2)) ∂levyMeasure θ < ∞ := by
  rw [lintegral_levyMeasure θ (by fun_prop), ENNReal.add_lt_top, lintegral_Ioi_split,
    ENNReal.add_lt_top]
  refine ⟨?_, ?_, ?_⟩
  · refine left_lintegral_rpow_lt_top (by linarith [hθ.1]) (p := 2)
      (by linarith [hθ.2]) 4 fun x hx => ?_
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_two, NNReal.coe_ofNat] using
      (min_le_right 1 (Real.log x ^ 2)).trans (log_sq_le_left hx)
  · refine right_lintegral_rpow_lt_top hθ (p := 2) (by linarith [hθ.2]) 1 fun x hx => ?_
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_two, NNReal.coe_one, one_mul] using
      (min_le_right 1 (Real.log x ^ 2)).trans (log_sq_le_right hx.1)
  · refine tail_lintegral_rpow_lt_top hθ (p := 0) (by linarith [hθ.1]) 1 fun x _ => ?_
    apply ENNReal.ofReal_le_ofReal
    simpa only [Real.rpow_zero, NNReal.coe_one, one_mul] using min_le_left 1 (Real.log x ^ 2)

private theorem exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  simpa only [one_add_one_eq_two] using Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)

/-- Exponential moments of the Lévy measure above the cutoff. -/
theorem lintegral_exp_levyMeasure_lt_top {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : q < 2 * θ + 1) :
    ∫⁻ y in Ioi (1 : ℝ), ENNReal.ofReal (Real.exp (q * y)) ∂levyMeasure θ < ∞ := by
  have hm : Measurable (fun y => ENNReal.ofReal (Real.exp (q * y))) := by fun_prop
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_levyMeasure θ
    (hm.indicator measurableSet_Ioi), ENNReal.add_lt_top, lintegral_Ioi_split, ENNReal.add_lt_top]
  have hzero (x : ℝ) (hx : 0 < x) (hxu : x ≤ 2) :
      (Ioi (1 : ℝ)).indicator (fun y => ENNReal.ofReal (Real.exp (q * y))) (Real.log x) = 0 := by
    apply indicator_of_notMem
    intro hy
    have hexp := Real.exp_lt_exp.mpr (show 1 < Real.log x from hy)
    rw [Real.exp_log hx] at hexp
    linarith [exp_one_gt_two]
  refine ⟨?_, ?_, ?_⟩
  · refine left_lintegral_rpow_lt_top (by linarith [hθ.1]) (p := 2)
      (by linarith [hθ.2]) 0 fun x hx => ?_
    rw [hzero x (by linarith [hx.1]) (by linarith [hx.2])]
    exact zero_le
  · refine right_lintegral_rpow_lt_top hθ (p := 2) (by linarith [hθ.2]) 0 fun x hx => ?_
    rw [hzero x (by linarith [hx.1]) hx.2.le]
    exact zero_le
  · refine tail_lintegral_rpow_lt_top hθ hq 1 fun x hx => ?_
    have hxpos : 0 < x := by linarith [show 2 ≤ x from hx]
    calc
      _ ≤ ENNReal.ofReal (Real.exp (q * Real.log x)) := by
        by_cases hy : Real.log x ∈ Ioi (1 : ℝ)
        · rw [indicator_of_mem hy]
        · rw [indicator_of_notMem hy]
          exact zero_le
      _ = _ := by rw [Real.rpow_def_of_pos hxpos, mul_comm (Real.log x) q, NNReal.coe_one, one_mul]

/-- Finiteness of the daughter contribution on the cumulant's domain. -/
theorem lintegral_daughter_levyMeasure_lt_top {θ q : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2)) (hq : θ < q) :
    ∫⁻ y in Iio (0 : ℝ), ENNReal.ofReal ((1 - Real.exp y) ^ q) ∂levyMeasure θ < ∞ := by
  have hm : Measurable (fun y => ENNReal.ofReal ((1 - Real.exp y) ^ q)) := by fun_prop
  rw [← lintegral_indicator measurableSet_Iio, lintegral_levyMeasure θ
    (hm.indicator measurableSet_Iio), ENNReal.add_lt_top, lintegral_Ioi_split, ENNReal.add_lt_top]
  have hzero (x : ℝ) (hx : 1 < x) :
      (Iio (0 : ℝ)).indicator (fun y => ENNReal.ofReal ((1 - Real.exp y) ^ q)) (Real.log x) = 0 :=
    indicator_of_notMem (show Real.log x ∉ Iio (0 : ℝ) from not_lt.mpr (Real.log_nonneg hx.le)) _
  refine ⟨?_, ?_, ?_⟩
  · refine left_lintegral_rpow_lt_top (by linarith [hθ.1]) hq 1 fun x hx => ?_
    have hxpos : 0 < x := by linarith [hx.1]
    rw [indicator_of_mem (show Real.log x ∈ Iio (0 : ℝ) from Real.log_neg hxpos hx.2),
      Real.exp_log hxpos, NNReal.coe_one, one_mul]
  · refine right_lintegral_rpow_lt_top hθ (p := 2) (by linarith [hθ.2]) 0 fun x hx => ?_
    rw [hzero x hx.1]
    exact zero_le
  · refine tail_lintegral_rpow_lt_top hθ (p := 0) (by linarith [hθ.1]) 0 fun x hx => ?_
    rw [hzero x (by linarith [show 2 ≤ x from hx])]
    exact zero_le

/-- The locally largest characteristics in `eq:PsiTheta`, with a free cutoff drift. -/
noncomputable def characteristics (θ : ℝ) (hθ : θ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (b : ℝ) : Characteristics where
  sigmaSq := 0
  drift := b
  levy := levyMeasure θ
  killing := 0
  levy_zero := levyMeasure_zero θ
  lintegral_min_sq_lt_top := lintegral_min_sq_levyMeasure_lt_top hθ
  exists_exp_moment :=
    ⟨1, zero_lt_one, lintegral_exp_levyMeasure_lt_top hθ (by linarith [hθ.1])⟩

end GrowthFragmentationMartingales.KappaTheta
