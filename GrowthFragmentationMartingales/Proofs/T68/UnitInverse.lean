/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Layercake

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.T68

/-- Layer cake for a unit-interval profile with an increasing inverse.
Only the comparison between values of the profile and inverse is needed. -/
theorem lintegral_pow_of_unit_inverse (F G : ℝ → ℝ) (hF : Measurable F)
    (hFr : MapsTo F (Icc 0 1) (Icc 0 1)) (hGr : MapsTo G (Icc 0 1) (Icc 0 1))
    (hInv : ∀ t ∈ Icc 0 1, ∀ x ∈ Icc 0 1, x < F t ↔ G x < t) (k : ℕ) :
    (∫⁻ t : ℝ in Icc 0 1, ENNReal.ofReal (F t ^ (k + 1))) =
      ∫⁻ x : ℝ in Icc 0 1, ENNReal.ofReal (1 - G x) * ENNReal.ofReal (((k : ℝ) + 1) * x ^ k) := by
  let g (x : ℝ) := ((k : ℝ) + 1) * x ^ k
  have hn : ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), 0 ≤ F t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using (hFr ht).1
  have hn' : ∀ᵐ x : ℝ ∂volume.restrict (Ioi 0), 0 ≤ g x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (by positivity) (pow_nonneg hx.le _)
  have hc : Continuous g := continuous_const.mul (continuous_id.pow k)
  have hint (y : ℝ) : (∫ x in 0..y, g x) = y ^ (k + 1) := by
    unfold g
    rw [intervalIntegral.integral_const_mul, integral_pow]
    field_simp
    simp
  have h := lintegral_comp_eq_lintegral_meas_lt_mul (volume.restrict (Icc 0 1))
    hn hF.aemeasurable (fun t _ => hc.intervalIntegrable _ _) hn'
  simp only [hint] at h
  have he : volume.restrict (Icc (0 : ℝ) 1) =
      (volume.restrict (Ioi 0)).restrict (Ioc 0 1) := by
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  calc
    _ = _ := h
    _ = _ := by
      conv_rhs => rw [he, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      by_cases h1 : x ≤ 1
      · have hxx : x ∈ Icc 0 1 := ⟨hx.le, h1⟩
        have hset : {t : ℝ | x < F t} ∩ Icc 0 1 = Ioc (G x) 1 := by
          ext t
          constructor
          · rintro ⟨ht, ht'⟩
            exact ⟨(hInv t ht' x hxx).mp ht, ht'.2⟩
          · intro ht
            have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨(hGr hxx).1.trans ht.1.le, ht.2⟩
            exact ⟨(hInv t ht' x hxx).mpr ht.1, ht'⟩
        rw [indicator_of_mem (show x ∈ Ioc 0 1 from ⟨hx, h1⟩), Measure.restrict_apply (measurableSet_lt measurable_const hF),
          hset, Real.volume_Ioc]
      · have hset : {t : ℝ | x < F t} ∩ Icc 0 1 = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun t ht => h1 ((le_of_lt ht.1).trans (hFr ht.2).2)
        rw [indicator_of_notMem (show x ∉ Ioc 0 1 from fun hh => h1 hh.2),
          Measure.restrict_apply (measurableSet_lt measurable_const hF), hset, measure_empty, zero_mul]

end GrowthFragmentationMartingales.T68
