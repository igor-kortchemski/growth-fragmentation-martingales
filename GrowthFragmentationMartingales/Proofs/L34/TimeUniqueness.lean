/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.L34.Discount
public import BGW.StableTrees.SupremumPotentialUniqueness
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

public section

open MeasureTheory Set
open scoped ENNReal

namespace GrowthFragmentationMartingales.N14

/-- Bounded measurable nonnegative time profiles with equal Laplace integrals
at all positive rates agree Lebesgue almost everywhere on the time half-line. -/
theorem ae_eq_of_discount_lintegral {F G : ℝ → ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hFC : ∀ t, F t ≤ C) (hGC : ∀ t, G t ≤ C)
    (he : ∀ a : ℝ, 0 < a → (∫⁻ t in Ici (0 : ℝ), discount a t * F t) =
      ∫⁻ t in Ici (0 : ℝ), discount a t * G t) :
    F =ᵐ[volume.restrict (Ici (0 : ℝ))] G := by
  let m := (volume : Measure ℝ).restrict (Ici 0)
  let d (H : ℝ → ℝ≥0∞) := m.withDensity (fun t => discount 1 t * H t)
  have hfin (H : ℝ → ℝ≥0∞) (hH : ∀ t, H t ≤ C) : IsFiniteMeasure (d H) := by
    refine ⟨?_⟩
    dsimp only [d]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      _ ≤ ∫⁻ t, discount 1 t * C ∂m := lintegral_mono fun t => by gcongr; exact hH t
      _ < ⊤ := by
        rw [lintegral_mul_const _ (measurable_discount 1)]
        change (∫⁻ t in Ici (0 : ℝ), discount 1 t) * C < ⊤
        rw [lintegral_discount_tail zero_lt_one]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hC)
  let := hfin F hFC
  let := hfin G hGC
  have hsupp (H : ℝ → ℝ≥0∞) : d H (Iio (0 : ℝ)) = 0 := by
    dsimp only [d, m]
    rw [withDensity_apply _ measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
    have hset : Iio (0 : ℝ) ∩ Ici 0 = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => h.1.not_ge h.2
    rw [hset, Measure.restrict_empty, lintegral_zero_measure]
  have hmoment (H : ℝ → ℝ≥0∞) (hH : Measurable H) (a : ℝ) :
      (∫ t, Real.exp (-a * t) ∂d H) =
        (∫⁻ t, discount (a + 1) t * H t ∂m).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
      (show AEStronglyMeasurable (fun t : ℝ => Real.exp (-a * t)) (d H) from
        (measurable_const.mul measurable_id).exp.aestronglyMeasurable)]
    change (∫⁻ t, discount a t ∂d H).toReal = _
    dsimp only [d]
    have hdH : Measurable (fun t => discount 1 t * H t) := (measurable_discount 1).mul hH
    rw [lintegral_withDensity_eq_lintegral_mul _ hdH (measurable_discount a)]
    congr 1
    apply lintegral_congr
    intro t
    change (discount 1 t * H t) * discount a t = discount (a + 1) t * H t
    rw [mul_right_comm]
    simp only [discount]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hd : d F = d G := by
    apply BGW.StableTrees.finiteMeasure_eq_of_laplace_on_nonneg (hsupp _) (hsupp _)
    intro a ha
    rw [hmoment F hF, hmoment G hG, he (a + 1) (by linarith)]
  have hd' := (withDensity_eq_iff_of_sigmaFinite ((measurable_discount 1).mul hF).aemeasurable
    ((measurable_discount 1).mul hG).aemeasurable).mp hd
  filter_upwards [hd'] with t ht
  change discount 1 t * F t = discount 1 t * G t at ht
  have hh : ENNReal.ofReal (Real.exp (-1 * t)) * F t =
      ENNReal.ofReal (Real.exp (-1 * t)) * G t := by simpa [discount] using ht
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).mp hh

end GrowthFragmentationMartingales.N14
