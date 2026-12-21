/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.NonLattice
public import GrowthFragmentationMartingales.Proofs.Entrance.Shift
public import Mathlib.Probability.Distributions.Exponential

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)

namespace GrowthFragmentationMartingales.N17

/-- The height reached by a fresh cycle when its trigger is an independent unit
exponential level. -/
@[expose] noncomputable def renewalStepLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (y : Ω → Path) : Measure ℝ :=
  (μ.prod (expMeasure 1)).map fun p => y p.1 (upperPassage p.2 (y p.1)).toNNReal

private theorem expMeasure_one_Ioo_pos (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    0 < expMeasure 1 (Ioo a b) := by
  change 0 < (volume.withDensity (exponentialPDF 1)) (Ioo a b)
  have hm : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  rw [withDensity_apply _ measurableSet_Ioo, setLIntegral_pos_iff hm]
  have he : Function.support (exponentialPDF 1) ∩ Ioo a b = Ioo a b := by
    refine inter_eq_right.mpr fun x hx => ?_
    exact (ENNReal.ofReal_pos.mpr (exponentialPDFReal_pos zero_lt_one (ha.trans_lt hx.1))).ne'
  rw [he, Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- For an admissible non-lattice spine, the cycle height law is a probability law
concentrated on strictly positive heights and satisfies the renewal non-lattice condition. -/
theorem renewalStepLaw_properties {c c' : Characteristics} {ωp : ℝ}
    (hc : c.IsAdmissible ωp) (hs : c'.IsShiftOf c ωp)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hy : IsDriver c' y ζ μ) (hlat : ¬ IsLatticeProcess y μ) :
    IsProbabilityMeasure (renewalStepLaw μ y) ∧ renewalStepLaw μ y (Ioi 0)ᶜ = 0 ∧
      BGW.Probability.IsNonLattice (renewalStepLaw μ y) := by
  let _ := hy.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  have hdrift := (shifted_driver_tendsto_atTop hc hs hy).mono fun _ hw => hw.2
  let H (p : Ω × ℝ) := y p.1 (upperPassage p.2 (y p.1)).toNNReal
  have hm : Measurable H :=
    DLoc.measurable_eval₂.comp (((N4.measurable_driverPath hy).comp measurable_fst).prodMk
      (ENNReal.measurable_toNNReal.comp (measurable_upperPassage measurable_snd
        (fun t => (hy.measurable t).comp measurable_fst) fun p => hy.cadlag p.1)))
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_,
    passageHeight_isNonLattice hy hdrift expMeasure_one_Ioo_pos hlat⟩
  have hpos : ∀ᵐ r ∂expMeasure 1, 0 < r := by
    have hzero : expMeasure 1 (Iic 0) = 0 := by
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with r hr
    exact lt_of_not_ge hr
  have hH : ∀ᵐ p ∂μ.prod (expMeasure 1), 0 < H p := by
    have h₁ : ∀ᵐ p ∂μ.prod (expMeasure 1), Tendsto (y p.1) atTop atTop :=
      Measure.quasiMeasurePreserving_fst.ae hdrift
    have h₂ : ∀ᵐ p ∂μ.prod (expMeasure 1), 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae hpos
    filter_upwards [h₁, h₂] with p hp hr
    exact hr.trans_le (level_le_at_upperPassage (hy.cadlag p.1) (upperPassage_lt_top hp))
  rw [renewalStepLaw, Measure.map_apply hm measurableSet_Ioi.compl, measure_eq_zero_iff_ae_notMem]
  exact hH.mono fun _ hw hn => hn hw

end GrowthFragmentationMartingales.N17
