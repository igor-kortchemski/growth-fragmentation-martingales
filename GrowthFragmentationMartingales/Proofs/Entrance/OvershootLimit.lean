/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.DirectRiemann
public import GrowthFragmentationMartingales.Proofs.Entrance.OvershootEquation
public import GrowthFragmentationMartingales.Proofs.Entrance.RenewalEquation

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

theorem measurable_driverOvershootTail {Ω : Type*} [MeasurableSpace Ω]
    {c : Characteristics} {μ : Measure Ω} {y : Ω → Path}
    {life : Ω → ℝ≥0∞} (hy : IsDriver c y life μ) (z : ℝ) :
    Measurable (driverOvershootTail μ y z) := by
  let _ := hy.isProbabilityMeasure
  let S : Set (Ω × ℝ) := {p | z < y p.1 (upperPassage p.2 (y p.1)).toNNReal - p.2}
  have hτ := measurable_upperPassage measurable_snd
    (fun t => (hy.measurable t).comp measurable_fst) fun p => hy.cadlag p.1
  have he := DLoc.measurable_eval₂.comp
    (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
      (ENNReal.measurable_toNNReal.comp hτ))
  have hs : MeasurableSet S := measurableSet_lt measurable_const (he.sub measurable_snd)
  exact (measurable_measure_prodMk_right (μ := μ) hs).ennreal_toReal.ite
    (measurableSet_le measurable_const measurable_id) measurable_const

private theorem driverOvershootTail_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Ω → Path) (z r : ℝ) :
    driverOvershootTail μ y z r ∈ Icc 0 1 := by
  unfold driverOvershootTail
  split_ifs
  · exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using (prob_le_one : μ _ ≤ 1))⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The probability of a positive-level crossing excess equals the convolution
of its one-cycle characteristic with the height renewal measure. -/
theorem driverOvershootTail_eq_renewalConvolution {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) (z r : ℝ) :
    driverOvershootTail μ y z r =
      ∫ h, overshootTailKernel μ y z (r - h) ∂BGW.Probability.renewalMeasure (renewalStepLaw μ y) := by
  let _ := hy.isProbabilityMeasure
  let ν := renewalStepLaw μ y
  obtain ⟨hν, hpos, _⟩ := renewalStepLaw_properties hc hs hy hlat
  let _ : IsProbabilityMeasure ν := hν
  let f := driverOvershootTail μ y z
  let k := overshootTailKernel μ y z
  have hfm : Measurable f := measurable_driverOvershootTail hy z
  have hkm : Measurable k := measurable_overshootTailKernel hy z
  have hf (r : ℝ) : f r ∈ Icc 0 1 := driverOvershootTail_mem_Icc μ y z r
  have hk (r : ℝ) : 0 ≤ k r := ENNReal.toReal_nonneg
  have hneg (r : ℝ) (hr : r < 0) : f r = 0 := ite_eq_right (not_le_of_gt hr)
  have heq (r : ℝ) : ENNReal.ofReal (f r) =
      ENNReal.ofReal (k r) + ∫⁻ h, ENNReal.ofReal (f (r - h)) ∂ν := by
    by_cases hr : 0 ≤ r
    · have hmeas : Measurable (fun h => f (r - h)) :=
        hfm.comp (measurable_const.sub measurable_id)
      have hint : Integrable (fun h => f (r - h)) ν :=
        (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
          (ae_of_all _ fun h => by rw [Real.norm_eq_abs, abs_of_nonneg (hf _).1]; exact (hf _).2)
      have hnon : 0 ≤ᵐ[ν] (fun h => f (r - h)) := ae_of_all _ fun h => (hf _).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint hnon,
        ← ENNReal.ofReal_add (hk _) (integral_nonneg_of_ae hnon)]
      exact congrArg ENNReal.ofReal
        (driverOvershootTail_renewalEquation hy (shifted_driver_tendsto_atTop hc hs hy) z hr)
    · have hkr : k r = 0 := overshootTailKernel_neg μ y z (lt_of_not_ge hr)
      rw [hneg _ (lt_of_not_ge hr), hkr, ENNReal.ofReal_zero, zero_add]
      symm
      apply lintegral_eq_zero_iff (hfm.ennreal_ofReal.comp (measurable_const.sub measurable_id)) |>.2
      have hpos' : ∀ᵐ h ∂ν, 0 < h := hpos
      filter_upwards [hpos'] with h hh
      change ENNReal.ofReal (f (r - h)) = 0
      rw [hneg _ (sub_neg.mpr ((lt_of_not_ge hr).trans hh)), ENNReal.ofReal_zero]
  have h := eq_renewalConvolution_of_equation ν hpos hfm.ennreal_ofReal hkm.ennreal_ofReal
    (fun x => ENNReal.ofReal_le_one.mpr (hf x).2)
    (fun x hx => by rw [hneg x hx, ENNReal.ofReal_zero]) heq r
  apply_fun ENNReal.toReal at h
  have hmk : Measurable (fun h => ENNReal.ofReal (k (r - h))) :=
    hkm.ennreal_ofReal.comp (measurable_const.sub measurable_id)
  rw [ENNReal.toReal_ofReal (hf r).1,
    ← integral_toReal hmk.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simpa only [ENNReal.toReal_ofReal (hk _)] using h

/-- The positive-excess tails converge to the mean cycle occupation above that
excess, normalized by the mean cycle height. -/
theorem tendsto_driverOvershootTail {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) {z : ℝ} (hz : 0 < z) :
    Tendsto (driverOvershootTail μ y z) atTop
      (𝓝 ((∫ u, u ∂renewalStepLaw μ y)⁻¹ * ∫ r in Ioi 0, overshootTailKernel μ y z r)) :=
  (tendsto_overshootTail_convolution hc hs hy hlat hz).congr
    (fun r => (driverOvershootTail_eq_renewalConvolution hc hs hy hlat z r).symm)

end GrowthFragmentationMartingales.N17
