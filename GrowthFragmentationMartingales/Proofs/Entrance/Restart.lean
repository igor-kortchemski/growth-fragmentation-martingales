/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import GrowthFragmentationMartingales.Proofs.Entrance.FirstPassage

public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open PlanarMapsGrowthFragmentations.TailAtomless (futurePath)

namespace GrowthFragmentationMartingales.N17

/-- Under infinite lifetime and drift to infinity, restarting at first passage gives the
original joint law of the centered path and lifetime. -/
theorem upperPassage_restart_law {Ω : Type*} [MeasurableSpace Ω] {c : Characteristics}
    {μ : Measure Ω} {y : Ω → Path} {ζ : Ω → ℝ≥0∞} (hy : IsDriver c y ζ μ)
    (hdrift : ∀ᵐ w ∂μ, ζ w = ⊤ ∧ Tendsto (y w) atTop atTop) (a : ℝ) :
    μ.map (fun w => (futurePath (y w) (upperPassage a (y w)).toNNReal,
      ζ w - ((upperPassage a (y w)).toNNReal : ℝ≥0∞))) =
      μ.map (fun w => (y w, ζ w)) := by
  let _ := hy.isProbabilityMeasure
  let τ (w : Ω) := upperPassage a (y w)
  let E := univ ∩ {w | τ w < ζ w}
  have hτ : Measurable τ := measurable_upperPassage measurable_const hy.measurable hy.cadlag
  have he : ∀ᵐ w ∂μ, w ∈ E := hdrift.mono fun w hw => by
    refine ⟨mem_univ _, ?_⟩
    change τ w < ζ w
    rw [hw.1]
    exact upperPassage_lt_top hw.2
  have hr := Measure.restrict_eq_self_of_ae_mem he
  have hE : μ E = 1 := by
    rw [← Measure.restrict_apply_univ, hr, measure_univ]
  have h := N6.map_driverRestart_stopped hy hτ MeasurableSet.univ
    (beforeCut_upperPassage hy.cadlag a)
  change (μ.restrict E).map _ = μ E • _ at h
  rwa [hr, hE, one_smul] at h

end GrowthFragmentationMartingales.N17
