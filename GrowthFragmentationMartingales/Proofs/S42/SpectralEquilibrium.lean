/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.S42.CellPassageRestart
public import GrowthFragmentationMartingales.Proofs.Entrance.CycleWindows

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
open BGW.Skorokhod (DLoc)
open PlanarMapsGrowthFragmentations.Xi (signedJump)

namespace GrowthFragmentationMartingales.N28

open N17

/-- In the spectrally negative case the equilibrium length bias depends only
on the trigger. The driver has its ordinary law independently of the trigger
and age. -/
theorem equilibriumCycleLaw_map_prodAssoc {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {c : Characteristics} {f : Ω → Path} {ζ : Ω → ℝ≥0∞}
    (hf : IsDriver c f ζ μ) (hDrift : ∀ᵐ w ∂μ, Tendsto (f w) atTop atTop)
    (hJump : ∀ᵐ w ∂μ, ∀ s, 0 < s → signedJump (f w) s ≤ 0) :
    (equilibriumCycleLaw μ f).map (MeasurableEquiv.prodAssoc : (Ω × ℝ) × ℝ ≃ᵐ Ω × (ℝ × ℝ)) =
      (ENNReal.ofReal (∫ h, h ∂renewalStepLaw μ f))⁻¹ •
        μ.prod (((expMeasure 1).prod volume).restrict {p | p.2 ∈ Ico 0 p.1}) := by
  let _ := hf.isProbabilityMeasure
  let _ := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  let E : (Ω × ℝ) × ℝ ≃ᵐ Ω × (ℝ × ℝ) := MeasurableEquiv.prodAssoc
  let ν := expMeasure 1
  let V : Set (ℝ × ℝ) := {p | p.2 ∈ Ico 0 p.1}
  have hpos : ∀ᵐ a ∂ν, 0 < a := by
    have hz : ν (Iic 0) = 0 := by
      change expMeasure 1 (Iic 0) = 0
      rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
      simp
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with a ha
    exact lt_of_not_ge ha
  have he : ∀ᵐ p : Ω × ℝ ∂μ.prod ν, cycleHeight f p = p.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (hDrift.and hJump),
      (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae hpos] with p hp ha
    exact eq_at_upperPassage_of_noPosJump (hf.cadlag p.1) (hf.zero p.1) hp.2 ha (upperPassage_lt_top hp.1)
  have hevent : cycleWindow f =ᵐ[(μ.prod ν).prod volume] E ⁻¹' (univ ×ˢ V) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ.prod ν) (ν := volume)).ae he] with p hp
    change (p.2 ∈ Ico 0 (cycleHeight f p.1)) = (p.1.1 ∈ (univ : Set Ω) ∧ p.2 ∈ Ico 0 p.1.2)
    rw [hp]
    simp
  have hV : MeasurableSet V := (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  change _ = _ • μ.prod ((ν.prod volume).restrict V)
  rw [equilibriumCycleLaw, Measure.restrict_congr_set hevent, Measure.map_smul _ E.measurable.aemeasurable,
    ← Measure.restrict_map E.measurable (MeasurableSet.univ.prod hV)]
  change _ • (Measure.map MeasurableEquiv.prodAssoc ((μ.prod ν).prod volume)).restrict _ = _
  rw [Measure.prodAssoc_prod, ← Measure.prod_restrict, Measure.restrict_univ]

end GrowthFragmentationMartingales.N28
